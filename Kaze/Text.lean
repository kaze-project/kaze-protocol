namespace Kaze

/-- The four whitespace characters allowed in JSON. -/
@[inline] def jsonWhitespace (c : Char) : Bool := c == ' ' || c == '\n' || c == '\r' || c == '\t'

end Kaze
