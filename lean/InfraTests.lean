import Infra

/-!
# Verification Test Suite for Compiled WHATWG Infra Definitions

Combines kernel-checked (`rfl`) proofs for structurally recursive / direct
definitions with compiled runtime assertions (`main : IO Unit` via `lake exe infra_tests`)
for well-founded (`termination_by`) functions, covering every compiled Infra
section and normative example in `infra.bs`, using standard Lean 4 kernel axioms only.
-/

namespace InfraTests

open Infra

/-! ## Kernel-Checked (`rfl`) Tests -/

-- Bytes & byte sequences
example : byteValue 0x40 = 64 := rfl
example : isASCIIByte 0x00 = true := rfl
example : isASCIIByte 0x7F = true := rfl
example : isASCIIByte 0x80 = false := rfl
example : isASCIIByte 0xFF = false := rfl

example : byteLower 0x41 = 0x61 := rfl
example : byteLower 0x5A = 0x7A := rfl
example : byteLower 0x61 = 0x61 := rfl
example : byteUpper 0x61 = 0x41 := rfl
example : byteUpper 0x7A = 0x5A := rfl
example : byteUpper 0x41 = 0x41 := rfl

example : byteLowercase [0x48, 0x49, 0x21, 0x61] = [0x68, 0x69, 0x21, 0x61] := rfl
example : byteUppercase [0x48, 0x69, 0x21, 0x7A] = [0x48, 0x49, 0x21, 0x5A] := rfl
example : isByteCaseInsensitive [0x48, 0x69] [0x68, 0x49] = true := rfl
example : isByteCaseInsensitive [0x48, 0x69] [0x68, 0x4A] = false := rfl
example : isomorphicDecode [0x48, 0x49] = ⟨"HI", by decide⟩ := rfl
example : (isomorphicDecode [0x48, 0x49]).val = "HI" := rfl
example : (isomorphicDecode [0x48, 0x49]).toList = ['H', 'I'] := rfl
example : (isomorphicDecode [0xFF]).val = "ÿ" := rfl
example : byteSequenceOfByteArray (byteSequenceToByteArray [0x48, 0x49]) = [0x48, 0x49] := rfl

-- CodePoint nominal type & scalar-value conversions (ADR 0006)
example : CodePoint.ofNat? 0 = some (CodePoint.ofNat 0) := rfl
example : CodePoint.ofNat? 0xD800 = some (CodePoint.ofNat 0xD800) := rfl
example : CodePoint.ofNat? 0x10FFFF = some (CodePoint.ofNat 0x10FFFF) := rfl
example : CodePoint.ofNat? 0x110000 = none := rfl
example : (CodePoint.ofNat 0x110000).toNat = 0 := rfl
example : (CodePoint.ofNat 0x110041).toNat = 0 := rfl
example : (CodePoint.ofChar 'A').toNat = 0x41 := rfl
example : (('🤔' : CodePoint)).toNat = 0x1F914 := rfl
example : (CodePoint.ofNat 0xD800).toChar? = none := rfl
example : (CodePoint.ofNat 0xDFFF).toChar? = none := rfl
example : (CodePoint.ofNat 0xD7FF).toChar? = some (Char.ofNat 0xD7FF) := rfl
example : (CodePoint.ofNat 0xE000).toChar? = some (Char.ofNat 0xE000) := rfl
example : (CodePoint.ofNat 0xD800).toChar = '\uFFFD' := rfl
example : (CodePoint.ofNat 0x1F4A9).toChar = '💩' := rfl
example : decide (CodePoint.ofNat 0x0041 < CodePoint.ofNat 0xD800) = true := rfl
example : decide (CodePoint.ofNat 0xD800 ≤ CodePoint.ofNat 0xDFFF) = true := rfl
example : compare (CodePoint.ofNat 0xD800) (CodePoint.ofNat 0xD800) = .eq := rfl

-- Code points (all 19 classes, polymorphic over Char and CodePoint)
example : codePointValue 'A' = 65 := rfl
example : codePointValue (CodePoint.ofNat 0xD83D) = 0xD83D := rfl
example : isLeadingSurrogate 'A' = false := rfl
example : isTrailingSurrogate 'A' = false := rfl
example : isSurrogate 'A' = false := rfl
example : isScalarValue 'A' = true := rfl
example : isScalarValue '🤔' = true := rfl

example : isLeadingSurrogate (CodePoint.ofNat 0xD7FF) = false := rfl
example : isLeadingSurrogate (CodePoint.ofNat 0xD800) = true := rfl
example : isLeadingSurrogate (CodePoint.ofNat 0xDBFF) = true := rfl
example : isLeadingSurrogate (CodePoint.ofNat 0xDC00) = false := rfl
example : isTrailingSurrogate (CodePoint.ofNat 0xDBFF) = false := rfl
example : isTrailingSurrogate (CodePoint.ofNat 0xDC00) = true := rfl
example : isTrailingSurrogate (CodePoint.ofNat 0xDFFF) = true := rfl
example : isTrailingSurrogate (CodePoint.ofNat 0xE000) = false := rfl
example : isSurrogate (CodePoint.ofNat 0xD7FF) = false := rfl
example : isSurrogate (CodePoint.ofNat 0xD800) = true := rfl
example : isSurrogate (CodePoint.ofNat 0xDFFF) = true := rfl
example : isSurrogate (CodePoint.ofNat 0xE000) = false := rfl
example : isSurrogate (CodePoint.ofNat 0x1F4A9) = false := rfl
example : isScalarValue (CodePoint.ofNat 0xD800) = false := rfl
example : isScalarValue (CodePoint.ofNat 0xDFFF) = false := rfl
example : isScalarValue (CodePoint.ofNat 0xD7FF) = true := rfl
example : isScalarValue (CodePoint.ofNat 0xE000) = true := rfl
example : isScalarValue (CodePoint.ofNat 0x1F4A9) = true := rfl
example : isNoncharacter (CodePoint.ofNat 0x10FFFF) = true := rfl
example : isASCIIDigit (CodePoint.ofNat 0x0037) = true := rfl
example : isASCIIDigit (CodePoint.ofNat 0xD800) = false := rfl

example : isNoncharacter (Char.ofNat 0xFDD0) = true := rfl
example : isNoncharacter (Char.ofNat 0xFDEF) = true := rfl
example : isNoncharacter (Char.ofNat 0xFDCF) = false := rfl
example : isNoncharacter (Char.ofNat 0xFDF0) = false := rfl
example : isNoncharacter (Char.ofNat 0xFFFE) = true := rfl
example : isNoncharacter (Char.ofNat 0xFFFF) = true := rfl
example : isNoncharacter (Char.ofNat 0x10FFFE) = true := rfl
example : isNoncharacter (Char.ofNat 0x10FFFF) = true := rfl
example : isNoncharacter (Char.ofNat 0x10FFFD) = false := rfl

example : isASCIICodePoint '\x00' = true := rfl
example : isASCIICodePoint (Char.ofNat 0x7F) = true := rfl
example : isASCIICodePoint (Char.ofNat 0x80) = false := rfl

example : isASCIITabOrNewline '\t' = true := rfl
example : isASCIITabOrNewline '\n' = true := rfl
example : isASCIITabOrNewline '\r' = true := rfl
example : isASCIITabOrNewline ' ' = false := rfl

example : isASCIIWhitespace '\t' = true := rfl
example : isASCIIWhitespace '\n' = true := rfl
example : isASCIIWhitespace (Char.ofNat 0x000C) = true := rfl
example : isASCIIWhitespace '\r' = true := rfl
example : isASCIIWhitespace ' ' = true := rfl
example : isASCIIWhitespace 'a' = false := rfl

example : isC0Control '\x00' = true := rfl
example : isC0Control (Char.ofNat 0x1F) = true := rfl
example : isC0Control ' ' = false := rfl
example : isC0ControlOrSpace (Char.ofNat 0x1F) = true := rfl
example : isC0ControlOrSpace ' ' = true := rfl
example : isC0ControlOrSpace '!' = false := rfl
example : isControl (Char.ofNat 0x7F) = true := rfl
example : isControl (Char.ofNat 0x9F) = true := rfl
example : isControl (Char.ofNat 0xA0) = false := rfl

example : isASCIIDigit '0' = true := rfl
example : isASCIIDigit '9' = true := rfl
example : isASCIIDigit 'a' = false := rfl
example : isASCIIUpperHexDigit 'F' = true := rfl
example : isASCIIUpperHexDigit 'f' = false := rfl
example : isASCIILowerHexDigit 'f' = true := rfl
example : isASCIILowerHexDigit 'F' = false := rfl
example : isASCIIHexDigit 'A' = true := rfl
example : isASCIIHexDigit 'f' = true := rfl
example : isASCIIHexDigit 'g' = false := rfl

example : isASCIIUpperAlpha 'A' = true := rfl
example : isASCIIUpperAlpha 'z' = false := rfl
example : isASCIILowerAlpha 'z' = true := rfl
example : isASCIILowerAlpha 'A' = false := rfl
example : isASCIIAlpha 'M' = true := rfl
example : isASCIIAlpha 'm' = true := rfl
example : isASCIIAlpha '5' = false := rfl
example : isASCIIAlphanumeric '5' = true := rfl
example : isASCIIAlphanumeric 'Z' = true := rfl
example : isASCIIAlphanumeric '-' = false := rfl

-- Strings (`JSString` UTF-16 code units vs `String` scalar value strings)
example : stringLength "Hello" = 5 := rfl
example : stringCodePointLength "👽" = 1 := rfl
example : stringLength "👽" = 2 := rfl
example : stringLength ([0xD83D, 0xDCA9, 0xD800] : JSString) = 3 := rfl
example : stringCodePointLength ([0xD83D, 0xDCA9, 0xD800] : JSString) = 2 := rfl

-- `infra.bs` `#example-javascript-string-in-code-points` & UTF-16 round-trip invariants
example : JSString.toCodePoints [0xD83D, 0xDCA9, 0xD800] =
    [CodePoint.ofNat 0x1F4A9, CodePoint.ofNat 0xD800] := rfl
example : JSString.ofCodePoints (JSString.toCodePoints (JSString.ofString "a😀b")) =
    JSString.ofString "a😀b" := by decide
example : JSString.ofCodePoints (JSString.toCodePoints [0xD83D]) = [0xD83D] := rfl
example : JSString.ofCodePoints (JSString.toCodePoints [0xDC00]) = [0xDC00] := rfl
example : JSString.ofCodePoints (JSString.toCodePoints [0xD83D, 0xDCA9, 0xD800, 0x0041, 0xDC00]) =
    [0xD83D, 0xDCA9, 0xD800, 0x0041, 0xDC00] := rfl
example : JSString.ofCodePoints (JSString.toCodePoints [0xDC00, 0xD800]) = [0xDC00, 0xD800] := rfl
example : JSString.ofCodePoints (JSString.toCodePoints [0xD800, 0xD83D, 0xDCA9]) =
    [0xD800, 0xD83D, 0xDCA9] := rfl
example : JSString.toCodePoints (JSString.ofCodePoints [CodePoint.ofNat 0xD800, CodePoint.ofNat 0xDC00]) =
    [CodePoint.ofNat 0x10000] := rfl

example : isASCIIString "hello!~" = true := rfl
example : isASCIIString "café" = false := rfl
example : isASCIIString (JSString.ofString "hi") = true := rfl
example : isASCIIString ([0x0041, 0xD800] : JSString) = false := rfl
example : isIsomorphicString "ÿ" = true := rfl
example : isIsomorphicString "😀" = false := rfl
example : isIsomorphicString (JSString.ofString "ÿ") = true := rfl
example : isIsomorphicString ([0x00FF, 0xD800] : JSString) = false := rfl
example : isScalarValueString "😀" = true := by decide
example : isScalarValueString [0xD83D, 0xDCA9] = true := by decide
example : isScalarValueString [0xD83D] = false := rfl
example : isScalarValueString [0xDC00] = false := rfl
example : isScalarValueString [0xD83D, 0xDCA9, 0xD800] = false := by decide
example : isScalarValueString [0xDC00, 0xD800] = false := rfl
example : convertToScalarValueString "hello" = "hello" := rfl
example : convertToScalarValueString [0xD83D, 0xDCA9, 0xD800, 0x0041, 0xDC00] = "💩\uFFFDA\uFFFD" := rfl
example : convertToScalarValueString [0xDC00, 0xD800] = "\uFFFD\uFFFD" := rfl
example : convertToScalarValueString [0xD800, 0xD83D, 0xDCA9] = "\uFFFD💩" := rfl

example : codeUnitSubstring 1 3 "Hello world" = JSString.ofString "ell" := rfl
example : codeUnitSubstringByPositions 1 4 "Hello world" = JSString.ofString "ell" := rfl
example : codeUnitSubstringByPositions 0 0 "" = ([] : JSString) := rfl
example : codeUnitSubstringToEnd 6 "Hello world" = JSString.ofString "world" := rfl
example : codeUnitSubstring 0 2 "👽" = JSString.ofString "👽" := rfl
-- `infra.bs` `#example-code-unit-vs-point-substring`: splitting astral U+1F47D yields exact lone surrogates
example : codeUnitSubstring 0 1 "👽" = [0xD83D] := rfl
example : codeUnitSubstring 1 1 "👽" = [0xDC7D] := rfl
example : convertToScalarValueString (codeUnitSubstring 0 1 "👽") = "\uFFFD" := rfl
example : convertToScalarValueString (codeUnitSubstring 1 1 "👽") = "\uFFFD" := rfl

example : codePointSubstring "👽!" 0 1 = "👽" := rfl
example : codePointSubstringByPositions 1 2 "👽!" = "!" := rfl
example : codePointSubstringToEnd 1 "👽!" = "!" := rfl
example : codePointSubstring ([0xD83D, 0xDCA9, 0xD800, 0x0021] : JSString) 1 2 = [0xD800, 0x0021] := rfl
example : codePointSubstringByPositions 0 2 ([0xD83D, 0xDCA9, 0xD800] : JSString) =
    [0xD83D, 0xDCA9, 0xD800] := rfl
example : codePointSubstringToEnd 1 ([0xD83D, 0xDCA9, 0xD800] : JSString) = [0xD800] := rfl

-- Proof-carrying `ASCIIString` & `IsomorphicString` refinements (ADR 0008)
private def asciiSample : ASCIIString := ⟨"Hello", by decide⟩
private def isoSample : IsomorphicString := ⟨"ÿ!", by decide⟩

example : ASCIIString.of? "hello!~" = some ⟨"hello!~", by decide⟩ := rfl
example : ASCIIString.of? "café" = none := rfl
example : ASCIIString.of? "ÿ" = none := rfl
example : IsomorphicString.of? "ÿ" = some ⟨"ÿ", by decide⟩ := rfl
example : IsomorphicString.of? "😀" = none := rfl

-- Unambiguous coercion synthesis (`ASCIIString` -> `String`, `IsomorphicString`, `JSString`)
example : (asciiSample : String) = "Hello" := rfl
example : (asciiSample : IsomorphicString) = ⟨"Hello", by decide⟩ := rfl
example : (asciiSample : JSString) = JSString.ofString "Hello" := rfl
example : ((asciiSample : IsomorphicString) : String) = "Hello" := rfl
example : (isoSample : String) = "ÿ!" := rfl
example : (isoSample : JSString) = JSString.ofString "ÿ!" := rfl
example : asciiSample.toList = ['H', 'e', 'l', 'l', 'o'] := rfl
example : isoSample.toList = ['ÿ', '!'] := rfl

-- `DecidableEq` / `BEq`, `Inhabited`, `empty`, and `append`
example : (asciiSample == ⟨"Hello", by decide⟩) = true := rfl
example : (asciiSample == ASCIIString.empty) = false := rfl
example : (isoSample == ⟨"ÿ!", by decide⟩) = true := rfl
example : (default : ASCIIString) = ASCIIString.empty := rfl
example : (default : IsomorphicString) = IsomorphicString.empty := rfl
example : (ASCIIString.append ⟨"foo", by decide⟩ ⟨"bar", by decide⟩).val = "foobar" := rfl
example : ((⟨"foo", by decide⟩ : ASCIIString) ++ ⟨"bar", by decide⟩).val = "foobar" := rfl
example : (IsomorphicString.append ⟨"a", by decide⟩ ⟨"ÿ", by decide⟩).val = "aÿ" := rfl
example : ((⟨"a", by decide⟩ : IsomorphicString) ++ ⟨"ÿ", by decide⟩).val = "aÿ" := rfl
example : ASCIIString.empty.isEmpty = true := rfl
example : asciiSample.isEmpty = false := rfl
example : (ASCIIString.ofChar ':').val = ":" := rfl
example : (asciiSample.push '!').val = "Hello!" := rfl
example : (ASCIIString.ofList ['a', 'b'] (by decide)).val = "ab" := rfl
example : ((⟨"c|", by decide⟩ : ASCIIString).replaceAt 1 ':').val = "c:" := rfl
example : (ASCIIString.intercalate ⟨"/", by decide⟩
    [⟨"a", by decide⟩, ⟨"b", by decide⟩, ⟨"c", by decide⟩]).val = "a/b/c" := rfl
example : (ASCIIString.intercalate ⟨"/", by decide⟩ []).val = "" := rfl
example : Bikeshed2Lean.appendOption (none : Option ASCIIString) ⟨"a", by decide⟩ =
    some ⟨"a", by decide⟩ := rfl
example : Bikeshed2Lean.appendOption (some (⟨"a", by decide⟩ : ASCIIString)) ⟨"b", by decide⟩ =
    some ⟨"ab", by decide⟩ := rfl

-- Refined codecs (`isomorphicEncode`, `asciiEncode`, `asciiDecode`, `asciiDecode?`)
example : isomorphicEncode ⟨"HI", by decide⟩ = [0x48, 0x49] := rfl
example : isomorphicEncode ⟨"ÿ", by decide⟩ = [0xFF] := rfl
example : isomorphicEncode asciiSample = [0x48, 0x65, 0x6C, 0x6C, 0x6F] := rfl
example : asciiEncode ⟨"HI", by decide⟩ = [0x48, 0x49] := rfl
example : asciiDecode [0x48, 0x49] (by decide) = ⟨"HI", by decide⟩ := rfl
example : asciiDecode? [0x48, 0x49] = some ⟨"HI", by decide⟩ := rfl
example : asciiDecode? [0x48, 0x80] = none := rfl

-- Refined code-point types (`ASCIICodePoint`, `IsomorphicCodePoint`) & lossless `StringLike` round-trips
example : ASCIICodePoint.of? 'A' = some ⟨'A', by decide⟩ := rfl
example : ASCIICodePoint.of? 'ÿ' = none := rfl
example : ((⟨'A', by decide⟩ : ASCIICodePoint) : Char) = 'A' := rfl
example : (Bikeshed2Lean.CharLike.ofChar '.' : ASCIICodePoint).val = '.' := rfl
example : IsomorphicCodePoint.of? 'ÿ' = some ⟨'ÿ', by decide⟩ := rfl
example : IsomorphicCodePoint.of? '😀' = none := rfl
example : ((⟨'ÿ', by decide⟩ : IsomorphicCodePoint) : Char) = 'ÿ' := rfl
example : (Bikeshed2Lean.CharLike.ofChar 'ÿ' : IsomorphicCodePoint).val = 'ÿ' := rfl
example : (Bikeshed2Lean.StringLike.ofChars (Bikeshed2Lean.StringLike.toChars asciiSample) : ASCIIString) =
    asciiSample := Infra.StringLike.ofChars_toChars_asciiString asciiSample
example : Bikeshed2Lean.StringLike.toChars
    (Bikeshed2Lean.StringLike.ofChars [⟨'H', by decide⟩, ⟨'i', by decide⟩] : ASCIIString) =
    [⟨'H', by decide⟩, ⟨'i', by decide⟩] :=
  Infra.StringLike.toChars_ofChars_asciiString _
example : (Bikeshed2Lean.StringLike.ofChars (Bikeshed2Lean.StringLike.toChars isoSample) : IsomorphicString) =
    isoSample := Infra.StringLike.ofChars_toChars_isomorphicString isoSample
example : Bikeshed2Lean.StringLike.toChars
    (Bikeshed2Lean.StringLike.ofChars [⟨'ÿ', by decide⟩, ⟨'!', by decide⟩] : IsomorphicString) =
    [⟨'ÿ', by decide⟩, ⟨'!', by decide⟩] :=
  Infra.StringLike.toChars_ofChars_isomorphicString _

-- Polymorphic `Infra.*` directly on `ASCIIString` (via lossless `StringLike ASCIIString ASCIICodePoint`)
example : (Infra.asciiLowercase (⟨"HeLLo 123!", by decide⟩ : ASCIIString)).val = "hello 123!" := rfl
example : (Infra.asciiUppercase (⟨"HeLLo 123!", by decide⟩ : ASCIIString)).val = "HELLO 123!" := rfl
example : (Infra.stripNewlines (⟨"a\rb\nc\r\nd", by decide⟩ : ASCIIString)).val = "abcd" := rfl
example : (Infra.normalizeNewlines (⟨"a\r\nb\rc\nd", by decide⟩ : ASCIIString)).val = "a\nb\nc\nd" := rfl
example : (Infra.stripLeadingAndTrailingASCIIWhitespace (⟨" \t hi \r ", by decide⟩ : ASCIIString)).val = "hi" := rfl
example : (Infra.stripAndCollapseASCIIWhitespace (⟨" \t hi \n  there ", by decide⟩ : ASCIIString)).val = "hi there" := rfl
example : Infra.isASCIICaseInsensitive (⟨"HTTP", by decide⟩ : ASCIIString) (⟨"http", by decide⟩ : ASCIIString) = true := rfl

-- Polymorphic `Infra.*` directly on `IsomorphicString` (via lossless `StringLike IsomorphicString IsomorphicCodePoint`)
example : (Infra.asciiLowercase (⟨"HeLLo ÿ!", by decide⟩ : IsomorphicString)).val = "hello ÿ!" := rfl
example : (Infra.asciiUppercase (⟨"HeLLo ÿ!", by decide⟩ : IsomorphicString)).val = "HELLO ÿ!" := rfl
example : (Infra.stripNewlines (⟨"ÿ\r\nb\nc", by decide⟩ : IsomorphicString)).val = "ÿbc" := rfl
example : (Infra.normalizeNewlines (⟨"ÿ\r\nb\rc", by decide⟩ : IsomorphicString)).val = "ÿ\nb\nc" := rfl
example : (Infra.stripLeadingAndTrailingASCIIWhitespace (⟨" \t ÿ \r ", by decide⟩ : IsomorphicString)).val = "ÿ" := rfl
example : (Infra.stripAndCollapseASCIIWhitespace (⟨" \t ÿ \n  é ", by decide⟩ : IsomorphicString)).val = "ÿ é" := rfl
example : Infra.isASCIICaseInsensitive (⟨"Aÿ", by decide⟩ : IsomorphicString) (⟨"aÿ", by decide⟩ : IsomorphicString) = true := rfl

-- Codec bijection theorem instantiations
example : isomorphicEncode (isomorphicDecode [0x00, 0x41, 0x7F, 0x80, 0xFF]) =
    [0x00, 0x41, 0x7F, 0x80, 0xFF] := isomorphicEncode_isomorphicDecode _
example : isomorphicDecode (isomorphicEncode isoSample) = isoSample :=
    isomorphicDecode_isomorphicEncode isoSample
example : asciiDecode (asciiEncode asciiSample) (asciiEncode_all_isASCIIByte asciiSample) =
    asciiSample := asciiDecode_asciiEncode asciiSample
example : asciiEncode (asciiDecode [0x48, 0x49] (by decide)) = [0x48, 0x49] :=
    asciiEncode_asciiDecode [0x48, 0x49] (by decide)

example : asciiLowerChar 'Z' = 'z' := rfl
example : asciiLowerChar 'z' = 'z' := rfl
example : asciiLowerChar (CodePoint.ofNat 0xD800) = CodePoint.ofNat 0xD800 := rfl
example : asciiLowercase "HeLLo 123!" = "hello 123!" := rfl
example : asciiLowercase ([0x0041, 0xD800, 0x005A] : JSString) = [0x0061, 0xD800, 0x007A] := rfl
example : asciiUpperChar 'a' = 'A' := rfl
example : asciiUppercase "HeLLo 123!" = "HELLO 123!" := rfl
example : asciiUppercase ([0x0061, 0xDC00, 0x007A] : JSString) = [0x0041, 0xDC00, 0x005A] := rfl
example : isASCIICaseInsensitive "HTTP" "http" = true := rfl
example : isASCIICaseInsensitive "HTTP" "https" = false := rfl
example : isASCIICaseInsensitive ([0x0048, 0xD800] : JSString) ([0x0068, 0xD800] : JSString) = true := rfl
example : isASCIICaseInsensitive ([0x0048, 0xD800] : JSString) ([0x0068, 0xDC00] : JSString) = false := rfl

example : stripNewlines "a\rb\nc\r\nd" = "abcd" := rfl
example : stripNewlines ([0x0061, 0x000A, 0xD800, 0x000D, 0x0062] : JSString) = [0x0061, 0xD800, 0x0062] := rfl
example : normalizeNewlines "a\r\nb\rc\nd" = "a\nb\nc\nd" := rfl
example : normalizeNewlines ([0x0061, 0x000D, 0x000A, 0xD800, 0x000D] : JSString) =
    [0x0061, 0x000A, 0xD800, 0x000A] := rfl
example : stripLeadingAndTrailingASCIIWhitespace " \t\n hello world \r " = "hello world" := rfl
example : stripLeadingAndTrailingASCIIWhitespace ([0x0020, 0xD800, 0x0009] : JSString) = [0xD800] := rfl
example : stripAndCollapseASCIIWhitespace " \t hello \n\r  world \t " = "hello world" := rfl
example : stripAndCollapseASCIIWhitespace ([0x0020, 0xD800, 0x0009, 0x000A, 0xDC00, 0x0020] : JSString) =
    [0xD800, 0x0020, 0xDC00] := rfl

example : stringConcatenate ([] : List String) = "" := rfl
example : stringConcatenate ["a", "b", "c"] = "abc" := rfl
example : stringConcatenate ["a", "b", "c"] (some " ") = "a b c" := rfl
example : stringConcatenate ([[0xD800], [0x0041]] : List JSString) (some [0x002C]) =
    [0xD800, 0x002C, 0x0041] := rfl

-- Singletons
example : (Singleton.allowed == Singleton.blocked) = false := rfl
example : (Singleton.success == Singleton.failure) = false := rfl
example : (Singleton.failure == Singleton.failure) = true := rfl

-- Lists, stacks, queues, ordered sets, ordered maps
example : listExtend ["Erin Gilbert", "Abby Yates"] ["Jillian Holtzmann", "Patty Tolan"] =
    ["Erin Gilbert", "Abby Yates", "Jillian Holtzmann", "Patty Tolan"] := rfl
example : listRemove [1, 2, 3, 2] (fun x => x == 2) = true := rfl
example : listRemove [1, 3] (fun x => x == 2) = false := rfl
example : listIndices ["a", "b", "c"] = [0, 1, 2] := rfl
example : listSlice ["a", "b", "c", "d"] 1 3 = ["b", "c"] := rfl
example : listSlice ["a", "b", "c"] = ["a", "b", "c"] := rfl
example : listHasDuplicates [1, 2, 3, 2] = true := rfl
example : listHasDuplicates [1, 2, 3] = false := rfl
example : listClone ["a", "b", "c"] = ["a", "b", "c"] := rfl
example : listReverse [1, 2, 3] = [3, 2, 1] := rfl

example : stackPush [1, 2] 3 = [1, 2, 3] := rfl
example : stackPop [1, 2, 3] = (some 3, [1, 2]) := rfl
example : stackPeek [1, 2, 3] = some 3 := rfl
example : stackPop ([] : Stack Nat) = (none, []) := rfl
example : queueEnqueue [1, 2] 3 = [1, 2, 3] := rfl
example : queueDequeue [1, 2, 3] = (some 1, [2, 3]) := rfl
example : queueDequeue ([] : Queue Nat) = (none, []) := rfl

example : setCreate [1, 2, 1, 3, 2] = [1, 2, 3] := rfl
example : setAppend [1, 2] 2 = [1, 2] := rfl
example : setAppend [1, 2] 3 = [1, 2, 3] := rfl
example : setExtend [1, 2] [2, 3, 1, 4] = [1, 2, 3, 4] := rfl
example : setPrepend [1, 2] 2 = [1, 2] := rfl
example : setPrepend [1, 2] 0 = [0, 1, 2] := rfl
example : setReplace ["a", "b", "c"] "a" "c" = ["c", "b"] := rfl
example : setReplace ["c", "b", "a"] "a" "c" = ["c", "b"] := rfl
example : setReplace ["x", "y"] "a" "c" = ["x", "y"] := rfl
example : isSetSubset [1, 2] [2, 3, 1] = true := rfl
example : isSetSubset [1, 4] [2, 3, 1] = false := rfl
example : isSetSuperset [2, 3, 1] [1, 2] = true := rfl
example : isSetUnorderedEqual [1, 2] [2, 1] = true := rfl
example : isSetUnorderedEqual [1, 2] [1, 3] = false := rfl
example : setIntersection [1, 2, 3] [3, 1, 4] = [1, 3] := rfl
example : setUnion [1, 2] [2, 3] = [1, 2, 3] := rfl
example : setDifference [1, 2, 3] [2, 4] = [1, 3] := rfl
example : rangeInclusive 1 4 = [1, 2, 3, 4] := rfl
example : rangeExclusive 1 4 = [1, 2, 3] := rfl
example : rangeExclusive 4 4 = [] := rfl

example : mapGet [("a", "x"), ("b", "y")] "a" = some "x" := rfl
example : mapGet [("a", "x"), ("b", "y")] "a" (some "z") = some "x" := rfl
example : mapGet [("a", "x"), ("b", "y")] "c" (some "z") = some "z" := rfl
example : mapGet [("a", "x"), ("b", "y")] "c" = none := rfl
example : mapSet [("a", "x"), ("b", "y")] "a" "new" = [("a", "new"), ("b", "y")] := rfl
example : mapSet [("a", "x"), ("b", "y")] "c" "z" = [("a", "x"), ("b", "y"), ("c", "z")] := rfl
example : mapSize [("a", "x"), ("b", "y")] = 2 := rfl
example : mapIsEmpty ([] : OrderedMap String String) = true := rfl
example : mapIsEmpty [("a", "x")] = false := rfl
example : mapClone [("a", "x"), ("b", "y")] = [("a", "x"), ("b", "y")] := rfl

-- Namespaces
example : htmlNamespace = "http://www.w3.org/1999/xhtml" := rfl
example : mathmlNamespace = "http://www.w3.org/1998/Math/MathML" := rfl
example : svgNamespace = "http://www.w3.org/2000/svg" := rfl
example : xlinkNamespace = "http://www.w3.org/1999/xlink" := rfl
example : xmlNamespace = "http://www.w3.org/XML/1998/namespace" := rfl
example : xmlnsNamespace = "http://www.w3.org/2000/xmlns/" := rfl

/-! ## Runtime Assertions for Well-Founded (`termination_by`) Functions -/

private def checkEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"FAIL [{label}]: expected {repr expected}, got {repr actual}")

def runAll : IO Unit := do
  -- `CodePoint` `Repr` formatting (`Std.Format.pretty` is evaluated at runtime)
  checkEq "cp-repr-0" (reprStr (CodePoint.ofNat 0x0000)) "U+0000"
  checkEq "cp-repr-A" (reprStr (CodePoint.ofNat 0x0041)) "U+0041"
  checkEq "cp-repr-surrogate" (reprStr (CodePoint.ofNat 0xD83D)) "U+D83D"
  checkEq "cp-repr-astral" (reprStr (CodePoint.ofNat 0x1F4A9)) "U+1F4A9"
  checkEq "cp-repr-max" (reprStr (CodePoint.ofNat 0x10FFFF)) "U+10FFFF"

  -- Refinement `Repr` & well-founded polymorphic `Infra.strictlySplit` on `ASCIIString` & `IsomorphicString`
  checkEq "ascii-repr" (reprStr asciiSample) "\"Hello\""
  checkEq "iso-repr" (reprStr isoSample) "\"ÿ!\""
  checkEq "ascii-cp-repr" (reprStr (⟨'A', by decide⟩ : ASCIICodePoint)) "'A'"
  checkEq "iso-cp-repr" (reprStr (⟨'ÿ', by decide⟩ : IsomorphicCodePoint)) "'ÿ'"
  checkEq "ascii-strictlySplit"
    ((Infra.strictlySplit (⟨"a.b..c", by decide⟩ : ASCIIString) (Bikeshed2Lean.CharLike.ofChar '.')).map ASCIIString.val)
    ["a", "b", "", "c"]
  checkEq "iso-strictlySplit"
    ((Infra.strictlySplit (⟨"ÿ.b..é", by decide⟩ : IsomorphicString) (Bikeshed2Lean.CharLike.ofChar '.')).map IsomorphicString.val)
    ["ÿ", "b", "", "é"]

  -- Byte sequence prefix / starts-with / less-than
  checkEq "bytePrefix-empty" (isByteSequencePrefix [] [0x01, 0x02]) true
  checkEq "bytePrefix-match" (isByteSequencePrefix [0x01, 0x02] [0x01, 0x02, 0x03]) true
  checkEq "bytePrefix-longer" (isByteSequencePrefix [0x01, 0x02, 0x03] [0x01, 0x02]) false
  checkEq "bytePrefix-diff" (isByteSequencePrefix [0x01, 0x04] [0x01, 0x02, 0x03]) false
  checkEq "byteStartsWith-match" (byteSequenceStartsWith [0x01, 0x02, 0x03] [0x01, 0x02]) true
  checkEq "byteStartsWith-shorter" (byteSequenceStartsWith [0x01, 0x02] [0x01, 0x02, 0x03]) false
  checkEq "byteLessThan-eq" (isByteLessThan [0x01, 0x02] [0x01, 0x02]) false
  checkEq "byteLessThan-prefix" (isByteLessThan [0x01, 0x02] [0x01, 0x02, 0x00]) true
  checkEq "byteLessThan-super" (isByteLessThan [0x01, 0x02, 0x00] [0x01, 0x02]) false
  checkEq "byteLessThan-lt" (isByteLessThan [0x01, 0x02] [0x01, 0x03]) true
  checkEq "byteLessThan-gt" (isByteLessThan [0x01, 0x03] [0x01, 0x02]) false

  -- Code unit prefix / suffix / starts-with / ends-with / less-than
  checkEq "cuPrefix-match" (isCodeUnitPrefix "foo" "foobar") true
  checkEq "cuPrefix-diff" (isCodeUnitPrefix "bar" "foobar") false
  checkEq "strStartsWith-match" (stringStartsWith "!hello" "!") true
  checkEq "strStartsWith-miss" (stringStartsWith "hello" "!") false
  checkEq "cuSuffix-match" (isCodeUnitSuffix "bar" "foobar") true
  checkEq "cuSuffix-diff" (isCodeUnitSuffix "foo" "foobar") false
  checkEq "cuSuffix-longer" (isCodeUnitSuffix "foobarbaz" "foobar") false
  checkEq "cuSuffix-empty" (isCodeUnitSuffix "" "foobar") true
  checkEq "strEndsWith-match" (stringEndsWith "example.com." ".") true
  checkEq "strEndsWith-miss" (stringEndsWith "example.com" ".") false
  -- `infra.bs` `#example-code-unit-less-than`: U+1F600 (😀) < U+FF5E (～) in UTF-16 code units!
  checkEq "cuLessThan-emoji-tilde" (isCodeUnitLessThan "😀" "～") true
  checkEq "cuLessThan-tilde-emoji" (isCodeUnitLessThan "～" "😀") false
  checkEq "cuLessThan-prefix" (isCodeUnitLessThan "ab" "abc") true
  checkEq "cuLessThan-super" (isCodeUnitLessThan "abc" "ab") false
  checkEq "cuLessThan-eq" (isCodeUnitLessThan "abc" "abc") false
  -- Code-unit ops on `JSString` with lone surrogates
  checkEq "cuPrefix-surrogate-half" (isCodeUnitPrefix [0xD83D] (JSString.ofString "👽")) true
  checkEq "cuSuffix-surrogate-half" (isCodeUnitSuffix [0xDC7D] (JSString.ofString "👽")) true
  checkEq "cuLessThan-lone-surrogates" (isCodeUnitLessThan [0xD800] [0xD801]) true
  checkEq "cuLessThan-surrogate-prefix" (isCodeUnitLessThan [0xD83D] (JSString.ofString "👽")) true

  -- Collect, skip, and all 3 splitters (both `String` and `JSString` with lone surrogates)
  checkEq "collectCodePoints" (collectCodePoints isASCIIDigit "123abc" 0) ("123", 3)
  checkEq "collectCodePoints-js"
    (collectCodePoints isLeadingSurrogate ([0xD800, 0xDBFF, 0x0041] : JSString) 0)
    (([0xD800, 0xDBFF] : JSString), 2)
  checkEq "skipASCIIWhitespace" (skipASCIIWhitespace "  \tfoo" 0) 3
  checkEq "skipASCIIWhitespace-js" (skipASCIIWhitespace ([0x0020, 0x0009, 0xD800] : JSString) 0) 2
  checkEq "strictlySplit-basic" (strictlySplit "a,b,,c" ',') ["a", "b", "", "c"]
  checkEq "strictlySplit-empty" (strictlySplit "" ',') [""]
  checkEq "strictlySplit-trailing" (strictlySplit "a," ',') ["a", ""]
  checkEq "strictlySplit-js"
    (strictlySplit ([0xD800, 0x002C, 0xDC00] : JSString) (CodePoint.ofChar ','))
    ([[0xD800], [0xDC00]] : List JSString)
  checkEq "splitWS-basic" (splitOnASCIIWhitespace "  foo \t\n bar  baz ") ["foo", "bar", "baz"]
  checkEq "splitWS-only-ws" (splitOnASCIIWhitespace "   ") []
  checkEq "splitWS-js"
    (splitOnASCIIWhitespace ([0x0020, 0xD800, 0x0009, 0xDC00, 0x0020] : JSString))
    ([[0xD800], [0xDC00]] : List JSString)
  checkEq "splitCommas-basic" (splitOnCommas " a , b , , c ") ["a", "b", "", "c"]
  checkEq "splitCommas-empty" (splitOnCommas "") []
  checkEq "splitCommas-js"
    (splitOnCommas ([0x0020, 0xD800, 0x0020, 0x002C, 0x0020, 0xDC00] : JSString))
    ([[0xD800], [0xDC00]] : List JSString)

  -- `infra.bs` `#example-list-sort` (stable ascending & descending using `isCodeUnitLessThan`)
  checkEq "listSortAsc"
    (listSortAscending [(some 200, "OK"), (some 404, "Not Found"), (none, "OK")]
      (fun a b => isCodeUnitLessThan a.2 b.2))
    [(some 404, "Not Found"), (some 200, "OK"), (none, "OK")]
  checkEq "listSortDesc"
    (listSortDescending [(some 200, "OK"), (some 404, "Not Found"), (none, "OK")]
      (fun a b => isCodeUnitLessThan a.2 b.2))
    [(some 200, "OK"), (none, "OK"), (some 404, "Not Found")]

  IO.println "InfraTests: all runtime assertions passed."

end InfraTests

def main : IO Unit :=
  InfraTests.runAll
