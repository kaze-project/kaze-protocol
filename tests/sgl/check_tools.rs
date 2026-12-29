// Build as an example in SGLang's sglang-processor crate.
use futures::{StreamExt, executor::block_on, stream};
use serde::Deserialize;
use serde_json::Value;
use sglang_processor::*;
use std::io::BufRead;

#[derive(Deserialize)]
struct Request {
    parser: String,
    #[serde(default)]
    tools: Vec<Value>,
    #[serde(default)]
    chunks: Vec<String>,
    #[serde(default)]
    batch: bool,
    #[serde(default)]
    finish_with_text: bool,
    #[serde(default)]
    ids: Vec<Vec<i64>>,
    #[serde(default)]
    thinking: bool,
    #[serde(default)]
    eos: i64,
}
type Delta = (usize, Option<String>, String);

fn parse(x: Request, ds: Option<&DeepSeekOutput>) -> Result<Vec<Delta>, String> {
    let mut out = vec![];
    if x.parser == "deepseekv41" {
        let req = serde_json::json!({"messages":[{"role":"user","content":"test"}],
            "tools":x.tools, "chat_template_kwargs":{"thinking":x.thinking}});
        let mut p = ds
            .ok_or("DeepSeek replay requires tokenizer.json")?
            .for_request(&req, &Default::default(), true, true)?
            .parser();
        for chunk in x.ids {
            for d in p.step(&chunk, None).tool_calls {
                out.push((d.index, d.name, d.arguments));
            }
        }
        let stop = DeepSeekFinish::Stop(Some(DeepSeekStopMatch::Token(x.eos)));
        for d in p.finish(&[x.eos], stop).tool_calls {
            out.push((d.index, d.name, d.arguments));
        }
        return Ok(out);
    }
    let tools = x
        .tools
        .into_iter()
        .map(|t| dynamo_parsers::ToolDefinition {
            name: t["name"].as_str().unwrap().into(),
            parameters: t.get("parameters").cloned(),
            strict: t["strict"].as_bool(),
        })
        .collect::<Vec<_>>();
    if x.batch {
        let (calls, _) = block_on(parse_tool_calls(
            &x.parser,
            &x.chunks.concat(),
            Some(&tools),
        ))?;
        for (i, c) in calls.into_iter().enumerate() {
            out.push((i, Some(c.function.name), c.function.arguments));
        }
        return Ok(out);
    }
    let mut chunks = x.chunks;
    if !x.finish_with_text {
        chunks.push(String::new());
    }
    let n = chunks.len();
    let input = stream::iter(chunks.into_iter().enumerate().map(move |(i, text)| {
        Ok::<_, ProcessorError>(DecodedChatEvent {
            choice: 0,
            text,
            token_ids: vec![],
            finish_reason: (i + 1 == n).then_some(ChatFinishReason::Stop),
            logprobs: None,
            prompt_tokens: 1,
            completion_tokens: i as u64,
        })
    }));
    let p = ChatResponseProcessor::new(Some(x.parser), None, Some(tools), None, false, true, 1);
    block_on(async {
        let mut events = p.process_stream(input);
        while let Some(e) = events.next().await {
            if let ChatEvent::Delta {
                tool_calls: Some(cs),
                ..
            } = e.map_err(|e| e.to_string())?
            {
                for d in cs {
                    out.push((d.index as usize, d.name, d.arguments.unwrap_or_default()));
                }
            }
        }
        Ok(out)
    })
}
fn main() {
    let ds = std::env::args_os().nth(1).map(|path| {
        let data = std::fs::read_to_string(path).unwrap();
        let formatter = ChatFormatter::deepseek_v4(true, Some(&data)).unwrap();
        openai::ChatModel::for_formatter(&formatter)
            .deepseek
            .unwrap()
    });
    for line in std::io::stdin().lock().lines() {
        let req = serde_json::from_str(&line.unwrap()).unwrap();
        println!(
            "{}",
            serde_json::to_string(&parse(req, ds.as_ref())).unwrap()
        );
    }
}
