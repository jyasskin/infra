import Infra

/-!
Axiom audit for the compiled WHATWG Infra Standard (`Infra.Prelude` + `Infra.Generated`
+ `Infra.Spec` + `Infra.Solution`).
Every compiled definition and theorem must depend only on standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`, or none at all).
-/

-- Prelude primitive text types & conversions (ADR 0006)
#print axioms Infra.CodePoint.ofNat?
#print axioms Infra.CodePoint.ofNat
#print axioms Infra.CodePoint.ofChar
#print axioms Infra.CodePoint.toChar?
#print axioms Infra.CodePoint.toChar
#print axioms Infra.CodePoint.toUTF16Units
#print axioms Infra.JSString.toCodePoints
#print axioms Infra.JSString.ofCodePoints
#print axioms Infra.JSString.ofString

-- Bytes & byte sequences
#print axioms Infra.isASCIIByte
#print axioms Infra.byteLower
#print axioms Infra.byteLowercase
#print axioms Infra.byteUpper
#print axioms Infra.byteUppercase
#print axioms Infra.isByteCaseInsensitive
#print axioms Infra.isByteSequencePrefix
#print axioms Infra.byteSequenceStartsWith
#print axioms Infra.isByteLessThan
#print axioms Infra.isomorphicDecode

-- Code-point classes (all 19)
#print axioms Infra.isLeadingSurrogate
#print axioms Infra.isTrailingSurrogate
#print axioms Infra.isSurrogate
#print axioms Infra.isScalarValue
#print axioms Infra.isNoncharacter
#print axioms Infra.isASCIICodePoint
#print axioms Infra.isASCIITabOrNewline
#print axioms Infra.isASCIIWhitespace
#print axioms Infra.isC0Control
#print axioms Infra.isC0ControlOrSpace
#print axioms Infra.isControl
#print axioms Infra.isASCIIDigit
#print axioms Infra.isASCIIUpperHexDigit
#print axioms Infra.isASCIILowerHexDigit
#print axioms Infra.isASCIIHexDigit
#print axioms Infra.isASCIIUpperAlpha
#print axioms Infra.isASCIILowerAlpha
#print axioms Infra.isASCIIAlpha
#print axioms Infra.isASCIIAlphanumeric

-- Strings & splitters
#print axioms Infra.isASCIIString
#print axioms Infra.isIsomorphicString
#print axioms Infra.isScalarValueString
#print axioms Infra.convertToScalarValueString
#print axioms Infra.isCodeUnitPrefix
#print axioms Infra.stringStartsWith
#print axioms Infra.isCodeUnitSuffix
#print axioms Infra.stringEndsWith
#print axioms Infra.isCodeUnitLessThan
#print axioms Infra.codeUnitSubstring
#print axioms Infra.codeUnitSubstringByPositions
#print axioms Infra.codeUnitSubstringToEnd
#print axioms Infra.codePointSubstring
#print axioms Infra.codePointSubstringByPositions
#print axioms Infra.codePointSubstringToEnd
#print axioms Infra.isomorphicEncode
#print axioms Infra.asciiLowerChar
#print axioms Infra.asciiLowercase
#print axioms Infra.asciiUpperChar
#print axioms Infra.asciiUppercase
#print axioms Infra.isASCIICaseInsensitive
#print axioms Infra.asciiEncode
#print axioms Infra.asciiDecode
#print axioms Infra.stripNewlines
#print axioms Infra.normalizeNewlines
#print axioms Infra.stripLeadingAndTrailingASCIIWhitespace
#print axioms Infra.stripAndCollapseASCIIWhitespace
#print axioms Infra.collectCodePoints
#print axioms Infra.collectCodePoints_snd
#print axioms Infra.skipASCIIWhitespace
#print axioms Infra.skipASCIIWhitespace_eq
#print axioms Infra.strictlySplit
#print axioms Infra.splitOnASCIIWhitespace
#print axioms Infra.splitOnCommas
#print axioms Infra.stringConcatenate

-- Lists, stacks, queues, sets, maps, namespaces
#print axioms Infra.listExtend
#print axioms Infra.listRemove
#print axioms Infra.listIndices
#print axioms Infra.listSlice
#print axioms Infra.listHasDuplicates
#print axioms Infra.listClone
#print axioms Infra.listReverse
#print axioms Infra.stackPush
#print axioms Infra.queueEnqueue
#print axioms Infra.setAppend
#print axioms Infra.setCreate
#print axioms Infra.setExtend
#print axioms Infra.setPrepend
#print axioms Infra.setReplace
#print axioms Infra.isSetSubset
#print axioms Infra.isSetSuperset
#print axioms Infra.isSetUnorderedEqual
#print axioms Infra.setIntersection
#print axioms Infra.setUnion
#print axioms Infra.setDifference
#print axioms Infra.mapGet
#print axioms Infra.mapSize
#print axioms Infra.mapIsEmpty
#print axioms Infra.mapClone
#print axioms Infra.htmlNamespace
#print axioms Infra.mathmlNamespace
#print axioms Infra.svgNamespace
#print axioms Infra.xlinkNamespace
#print axioms Infra.xmlNamespace
#print axioms Infra.xmlnsNamespace

-- Generated refinement structures & post-Generated `Infra.Spec` / `Infra.Solution`
#print axioms Infra.ASCIIString.ext
#print axioms Infra.ASCIIString.of?
#print axioms Infra.ASCIIString.toList
#print axioms Infra.IsomorphicString.ext
#print axioms Infra.IsomorphicString.of?
#print axioms Infra.IsomorphicString.toList
#print axioms Infra.ASCIIString.empty
#print axioms Infra.IsomorphicString.empty
#print axioms Infra.ASCIIString.toIsomorphic
#print axioms Infra.ASCIIString.append
#print axioms Infra.IsomorphicString.append
#print axioms Infra.ASCIIString.isEmpty
#print axioms Infra.ASCIIString.isEmpty_eq_false_iff
#print axioms Infra.ASCIIString.ofChar
#print axioms Infra.ASCIIString.push
#print axioms Infra.ASCIIString.ofList
#print axioms Infra.ASCIIString.replaceAt
#print axioms Infra.ASCIIString.intercalate
#print axioms Infra.ASCIIString.toList_intercalate
#print axioms Infra.IsomorphicString.intercalate
#print axioms Infra.IsomorphicString.toList_intercalate
#print axioms Infra.IsomorphicString.mem_toList_le
#print axioms Infra.ASCIIString.beq_eq
#print axioms Infra.IsomorphicString.beq_eq
#print axioms Infra.ASCIIString.mem_toList_isASCII
#print axioms Infra.isASCIIString_of_forall
#print axioms Infra.isASCIIString_append
#print axioms Infra.isASCIIString_push
#print axioms Infra.isASCIIString_ofList
#print axioms Infra.isASCIIString_replaceAt
#print axioms Infra.isASCIICodePoint_of_isASCIIDigit
#print axioms Infra.isASCIICodePoint_of_isASCIIAlpha
#print axioms Infra.isASCIICodePoint_of_isASCIIAlphanumeric
#print axioms Infra.isASCIICodePoint_asciiLowerChar
#print axioms Infra.isASCIICodePoint_asciiUpperChar
#print axioms Infra.ASCIICodePoint.ext
#print axioms Infra.ASCIICodePoint.of?
#print axioms Infra.ASCIICodePoint.ofNat
#print axioms Infra.ASCIICodePoint.ofChar
#print axioms Infra.ASCIIString.toCodePoints
#print axioms Infra.ASCIIString.ofCodePoints
#print axioms Infra.StringLike.ofChars_toChars_asciiString
#print axioms Infra.StringLike.toChars_ofChars_asciiString
#print axioms Infra.IsomorphicCodePoint.ext
#print axioms Infra.IsomorphicCodePoint.of?
#print axioms Infra.IsomorphicCodePoint.ofNat
#print axioms Infra.IsomorphicCodePoint.ofChar
#print axioms Infra.IsomorphicString.toCodePoints
#print axioms Infra.IsomorphicString.ofCodePoints
#print axioms Infra.StringLike.ofChars_toChars_isomorphicString
#print axioms Infra.StringLike.toChars_ofChars_isomorphicString
#print axioms Infra.asciiDecode?
#print axioms Infra.isASCIIString_asciiLowercase
#print axioms Infra.isASCIIString_asciiUppercase
#print axioms Infra.isASCIIString_stripNewlines
#print axioms Infra.isASCIIString_normalizeNewlines
#print axioms Infra.isASCIIString_stripLeadingAndTrailingASCIIWhitespace
#print axioms Infra.isASCIIString_stripAndCollapseASCIIWhitespace
#print axioms Infra.isASCIIString_strictlySplit
#print axioms Infra.asciiLowercase_asciiString_val
#print axioms Infra.asciiLowercase_isomorphicString_val
#print axioms Infra.asciiUppercase_asciiString_val
#print axioms Infra.asciiUppercase_isomorphicString_val
#print axioms Infra.stripNewlines_asciiString_val
#print axioms Infra.stripNewlines_isomorphicString_val
#print axioms Infra.normalizeNewlines_asciiString_val
#print axioms Infra.normalizeNewlines_isomorphicString_val
#print axioms Infra.stripLeadingAndTrailingASCIIWhitespace_asciiString_val
#print axioms Infra.stripLeadingAndTrailingASCIIWhitespace_isomorphicString_val
#print axioms Infra.stripAndCollapseASCIIWhitespace_asciiString_val
#print axioms Infra.stripAndCollapseASCIIWhitespace_isomorphicString_val
#print axioms Infra.strictlySplit_asciiString_map_val
#print axioms Infra.strictlySplit_isomorphicString_map_val
#print axioms Infra.isomorphicEncode_isomorphicDecode
#print axioms Infra.isomorphicDecode_isomorphicEncode
#print axioms Infra.asciiEncode_all_isASCIIByte
#print axioms Infra.asciiDecode_asciiEncode
#print axioms Infra.asciiEncode_asciiDecode
