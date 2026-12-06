module

public import Infra.Spec

/-!
# Proofs of Infra Refinement Preservation, Polymorphic Bridges, and Codec Bijections

Internal proof module privately imported by `Infra.Solution` (ADR 0010).
Intermediate helper lemmas remain hidden behind `Infra.Solution`'s private import;
only the curated theorems re-exported in `Infra.Solution` are visible to downstream
packages importing `Infra`.
-/

namespace Infra.Proofs

open Bikeshed2Lean
open Infra

/-! ## Private Sequence-Membership Helper Lemmas -/

private theorem mem_dropWhile {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {x : α}, x ∈ Bikeshed2Lean.dropWhile p xs → x ∈ xs
  | [], _, hx => hx
  | y :: ys, x, hx => by
      simp only [Bikeshed2Lean.dropWhile] at hx
      split at hx
      · exact List.mem_cons_of_mem y (mem_dropWhile p ys hx)
      · exact hx

private theorem mem_trimList {α : Type} (p : α → Bool) (xs : List α) {x : α}
    (hx : x ∈ Bikeshed2Lean.trimList p xs) : x ∈ xs := by
  simp only [Bikeshed2Lean.trimList, Bikeshed2Lean.dropWhileEnd, List.mem_reverse] at hx
  exact mem_dropWhile p xs (List.mem_reverse.mp (mem_dropWhile p (Bikeshed2Lean.dropWhile p xs).reverse hx))

private theorem mem_collapseRunsAux {α : Type} (p : α → Bool) (rep : α) :
    ∀ (inRun : Bool) (xs : List α) {x : α},
      x ∈ Bikeshed2Lean.collapseRunsAux p rep inRun xs → x = rep ∨ x ∈ xs
  | _, [], _, hx => by simp [Bikeshed2Lean.collapseRunsAux] at hx
  | inRun, y :: ys, x, hx => by
      simp only [Bikeshed2Lean.collapseRunsAux] at hx
      split at hx
      · split at hx
        · cases mem_collapseRunsAux p rep true ys hx with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (List.mem_cons_of_mem y h)
        · simp only [List.mem_cons] at hx
          cases hx with
          | inl h => exact Or.inl h
          | inr h =>
              cases mem_collapseRunsAux p rep true ys h with
              | inl h1 => exact Or.inl h1
              | inr h2 => exact Or.inr (List.mem_cons_of_mem y h2)
      · simp only [List.mem_cons] at hx
        cases hx with
        | inl h => exact Or.inr (by simp [h])
        | inr h =>
            cases mem_collapseRunsAux p rep false ys h with
            | inl h1 => exact Or.inl h1
            | inr h2 => exact Or.inr (List.mem_cons_of_mem y h2)

private theorem mem_replacePair {α : Type} [BEq α] (a b rep : α) :
    ∀ (xs : List α) {x : α}, x ∈ Bikeshed2Lean.replacePair a b rep xs → x = rep ∨ x ∈ xs
  | [], _, hx => by simp [Bikeshed2Lean.replacePair] at hx
  | [y], _, hx => Or.inr hx
  | y :: z :: rest, x, hx => by
      simp only [Bikeshed2Lean.replacePair] at hx
      split at hx
      · simp only [List.mem_cons] at hx
        cases hx with
        | inl h => exact Or.inl h
        | inr h =>
            cases mem_replacePair a b rep rest h with
            | inl h1 => exact Or.inl h1
            | inr h2 => exact Or.inr (List.mem_cons_of_mem y (List.mem_cons_of_mem z h2))
      · simp only [List.mem_cons] at hx
        cases hx with
        | inl h => exact Or.inr (by simp [h])
        | inr h =>
            cases mem_replacePair a b rep (z :: rest) h with
            | inl h1 => exact Or.inl h1
            | inr h2 => exact Or.inr (List.mem_cons_of_mem y h2)

private theorem mem_collectWhileAux {α : Type} (p : α → Bool) (xs : List α) (pos : Nat)
    (acc : List α) {x : α} (hx : x ∈ (Bikeshed2Lean.collectWhileAux p xs pos acc).1) :
    x ∈ acc ∨ x ∈ xs := by
  unfold Bikeshed2Lean.collectWhileAux at hx
  split at hx
  · rename_i hlt
    split at hx
    · have ih := mem_collectWhileAux p xs (pos + 1) (acc ++ [xs[pos]]) hx
      cases ih with
      | inl hmem =>
          simp only [List.mem_append, List.mem_singleton] at hmem
          cases hmem with
          | inl ha => exact Or.inl ha
          | inr heq => exact Or.inr (heq ▸ List.getElem_mem hlt)
      | inr hxs => exact Or.inr hxs
    · exact Or.inl hx
  · exact Or.inl hx
termination_by xs.length - pos
decreasing_by omega

private theorem mem_collectWhile {α : Type} (p : α → Bool) (xs : List α) (pos : Nat)
    {x : α} (hx : x ∈ (Bikeshed2Lean.collectWhile p xs pos).1) : x ∈ xs := by
  have h := mem_collectWhileAux p xs pos [] hx
  simpa using h

/-! ## `ASCIIString` Preservation Proofs (on `String`) -/

/-- Every `ASCII string` is an `isomorphic string`. -/
public theorem isIsomorphicString_of_isASCIIString (s : String) (h : isASCIIString s = true) :
    isIsomorphicString s = true :=
  (ASCIIString.toIsomorphic ⟨s, h⟩).valid

public theorem isASCIIString_asciiLowercase (s : String) (h : isASCIIString s = true) :
    isASCIIString (asciiLowercase s) = true := by
  simp only [isASCIIString, asciiLowercase, StringLike.toChars_string, StringLike.ofChars_string,
    String.toList_ofList, List.all_eq_true, List.mem_map] at h ⊢
  rintro _ ⟨c, hc, rfl⟩
  exact isASCIICodePoint_asciiLowerChar c (h c hc)

public theorem isASCIIString_asciiUppercase (s : String) (h : isASCIIString s = true) :
    isASCIIString (asciiUppercase s) = true := by
  simp only [isASCIIString, asciiUppercase, StringLike.toChars_string, StringLike.ofChars_string,
    String.toList_ofList, List.all_eq_true, List.mem_map] at h ⊢
  rintro _ ⟨c, hc, rfl⟩
  exact isASCIICodePoint_asciiUpperChar c (h c hc)

public theorem isASCIIString_stripNewlines (s : String) (h : isASCIIString s = true) :
    isASCIIString (stripNewlines s) = true := by
  simp only [isASCIIString, stripNewlines, StringLike.toChars_string, StringLike.ofChars_string,
    String.toList_ofList, List.all_eq_true, List.mem_filter] at h ⊢
  intro c hc
  exact h c hc.1

public theorem isASCIIString_normalizeNewlines (s : String) (h : isASCIIString s = true) :
    isASCIIString (normalizeNewlines s) = true := by
  simp only [isASCIIString, normalizeNewlines, StringLike.toChars_string, StringLike.ofChars_string,
    String.toList_ofList, CharLike.ofChar_char, List.all_eq_true, List.mem_map] at h ⊢
  rintro _ ⟨c, hc, rfl⟩
  split
  · decide
  · cases mem_replacePair '\r' '\n' '\n' s.toList hc with
    | inl heq => subst heq; decide
    | inr hmem => exact h c hmem

public theorem isASCIIString_stripLeadingAndTrailingASCIIWhitespace (s : String)
    (h : isASCIIString s = true) :
    isASCIIString (stripLeadingAndTrailingASCIIWhitespace s) = true := by
  simp only [isASCIIString, stripLeadingAndTrailingASCIIWhitespace, StringLike.toChars_string,
    StringLike.ofChars_string, String.toList_ofList, List.all_eq_true] at h ⊢
  intro c hc
  exact h c (mem_trimList isASCIIWhitespace s.toList hc)

public theorem isASCIIString_stripAndCollapseASCIIWhitespace (s : String)
    (h : isASCIIString s = true) :
    isASCIIString (stripAndCollapseASCIIWhitespace s) = true := by
  simp only [isASCIIString, stripAndCollapseASCIIWhitespace, StringLike.toChars_string,
    StringLike.ofChars_string, String.toList_ofList, CharLike.ofChar_char,
    List.all_eq_true] at h ⊢
  intro c hc
  have h1 := mem_trimList isASCIIWhitespace _ hc
  cases mem_collapseRunsAux isASCIIWhitespace ' ' false s.toList h1 with
  | inl heq => subst heq; decide
  | inr hmem => exact h c hmem

private theorem isASCIIString_collectCodePoints_fst (cond : Char → Bool) (s : String) (pos : Nat)
    (h : isASCIIString s = true) :
    isASCIIString (collectCodePoints cond s pos).1 = true := by
  simp only [isASCIIString, collectCodePoints, StringLike.toChars_string,
    StringLike.ofChars_string, String.toList_ofList, List.all_eq_true] at h ⊢
  intro c hc
  exact h c (mem_collectWhile cond s.toList pos hc)

private theorem isASCIIString_strictlySplit_loop (s : String) (d : Char)
    (h : isASCIIString s = true) (pos : Nat) (toks : List String)
    (htoks : ∀ t ∈ toks, isASCIIString t = true) :
    ∀ t ∈ (match strictlySplit.whileLoop_3 s d pos toks with
           | .error r => r
           | .ok (_, r) => r), isASCIIString t = true := by
  intro t ht
  rw [strictlySplit.whileLoop_3.eq_def] at ht
  by_cases hlt : pos < s.toList.length
  · simp only [StringLike.toChars_string, hlt, ↓reduceIte] at ht
    have hcw : isASCIIString (collectCodePoints (fun c => c != d) s (pos + 1)).1 = true :=
      isASCIIString_collectCodePoints_fst (fun c => c != d) s (pos + 1) h
    have htoks' : ∀ u ∈ Infra.listAppend toks (collectCodePoints (fun c => c != d) s (pos + 1)).1,
        isASCIIString u = true := by
      intro u hu
      simp only [Infra.listAppend, List.mem_append, List.mem_singleton] at hu
      cases hu with
      | inl hm => exact htoks u hm
      | inr heq => exact heq ▸ hcw
    exact isASCIIString_strictlySplit_loop s d h
      (collectCodePoints (fun c => c != d) s (pos + 1)).2 _ htoks' t ht
  · simp only [StringLike.toChars_string, hlt, ↓reduceIte] at ht
    exact htoks t ht
termination_by s.toList.length - pos
decreasing_by
  have hge := Bikeshed2Lean.collectWhile_ge (fun c => c != d) s.toList (pos + 1)
  simp only [collectCodePoints_snd, StringLike.toChars_string] at *
  omega

public theorem isASCIIString_strictlySplit (s : String) (d : Char) (h : isASCIIString s = true) :
    ∀ t ∈ strictlySplit s d, isASCIIString t = true := by
  dsimp only [strictlySplit]
  have hfirst : isASCIIString (collectCodePoints (fun c => c != d) s 0).1 = true :=
    isASCIIString_collectCodePoints_fst (fun c => c != d) s 0 h
  have htoks0 : ∀ t ∈ Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1,
      isASCIIString t = true := by
    intro t ht
    simp only [Infra.listAppend, List.nil_append, List.mem_singleton] at ht
    exact ht ▸ hfirst
  have hloop := isASCIIString_strictlySplit_loop s d h
    (collectCodePoints (fun c => c != d) s 0).2
    (Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1) htoks0
  cases hres : strictlySplit.whileLoop_3 s d
    (collectCodePoints (fun c => c != d) s 0).2
    (Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1) with
  | error r => rw [hres] at hloop; exact hloop
  | ok p => rw [hres] at hloop; exact hloop

/-! ## Polymorphic `Infra.*` Bridge Proofs for `ASCIIString` & `IsomorphicString` -/

private theorem map_dropWhile {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hp : ∀ a, p a = q (f a)) :
    ∀ xs : List α, (Bikeshed2Lean.dropWhile p xs).map f = Bikeshed2Lean.dropWhile q (xs.map f)
  | [] => rfl
  | x :: xs => by
      simp only [Bikeshed2Lean.dropWhile, List.map_cons, hp x]
      split
      · exact map_dropWhile f p q hp xs
      · rfl

private theorem map_trimList {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hp : ∀ a, p a = q (f a)) (xs : List α) :
    (Bikeshed2Lean.trimList p xs).map f = Bikeshed2Lean.trimList q (xs.map f) := by
  simp only [Bikeshed2Lean.trimList, Bikeshed2Lean.dropWhileEnd, List.map_reverse,
    map_dropWhile f p q hp]

private theorem map_collapseRunsAux {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hp : ∀ a, p a = q (f a)) (rep : α) :
    ∀ (inRun : Bool) (xs : List α),
      (Bikeshed2Lean.collapseRunsAux p rep inRun xs).map f =
        Bikeshed2Lean.collapseRunsAux q (f rep) inRun (xs.map f)
  | _, [] => rfl
  | inRun, x :: xs => by
      simp only [Bikeshed2Lean.collapseRunsAux, List.map_cons, hp x]
      split
      · split
        · exact map_collapseRunsAux f p q hp rep true xs
        · simp [map_collapseRunsAux f p q hp rep true xs]
      · simp [map_collapseRunsAux f p q hp rep false xs]

private theorem map_replacePair {α β : Type} [BEq α] [BEq β] (f : α → β) (a b rep : α)
    (heq : ∀ x y : α, (x == y) = (f x == f y)) :
    ∀ xs : List α,
      (Bikeshed2Lean.replacePair a b rep xs).map f =
        Bikeshed2Lean.replacePair (f a) (f b) (f rep) (xs.map f)
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      simp only [Bikeshed2Lean.replacePair, List.map_cons, heq x a, heq y b]
      split
      · simp [map_replacePair f a b rep heq rest]
      · simp [map_replacePair f a b rep heq (y :: rest)]

private theorem map_collectWhileAux {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hp : ∀ a, p a = q (f a)) (xs : List α) (pos : Nat) (acc : List α) :
    ((Bikeshed2Lean.collectWhileAux p xs pos acc).1.map f,
      (Bikeshed2Lean.collectWhileAux p xs pos acc).2) =
      Bikeshed2Lean.collectWhileAux q (xs.map f) pos (acc.map f) := by
  unfold Bikeshed2Lean.collectWhileAux
  by_cases hlt : pos < xs.length
  · have hlt' : pos < (xs.map f).length := by simpa using hlt
    simp only [hlt, hlt', ↓reduceDIte, List.getElem_map, hp]
    split
    · have ih := map_collectWhileAux f p q hp xs (pos + 1) (acc ++ [xs[pos]])
      simpa [List.map_append] using ih
    · rfl
  · have hlt' : ¬(pos < (xs.map f).length) := by simpa using hlt
    simp only [hlt, hlt', ↓reduceDIte]
termination_by xs.length - pos
decreasing_by omega

private theorem map_collectWhile {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hp : ∀ a, p a = q (f a)) (xs : List α) (pos : Nat) :
    ((Bikeshed2Lean.collectWhile p xs pos).1.map f, (Bikeshed2Lean.collectWhile p xs pos).2) =
      Bikeshed2Lean.collectWhile q (xs.map f) pos :=
  map_collectWhileAux f p q hp xs pos []

private theorem strictlySplit_loop_map_proj {S C : Type} [StringLike S C] [CharLike C]
    (projS : S → String) (projC : C → Char)
    (hto : ∀ s : S, (StringLike.toChars s : List C).map projC = (projS s).toList)
    (hof : ∀ cs : List C, projS (StringLike.ofChars cs) = String.ofList (cs.map projC))
    (hbeq : ∀ x y : C, (x == y) = (projC x == projC y))
    (s : S) (d : C) (pos : Nat) (toks : List S) :
    (match strictlySplit.whileLoop_3 s d pos toks with
     | .error r => r
     | .ok (_, r) => r).map projS =
      match strictlySplit.whileLoop_3 (projS s) (projC d) pos (toks.map projS) with
      | .error r => r
      | .ok (_, r) => r := by
  have hL := strictlySplit.whileLoop_3.eq_def s d pos toks
  have hR := strictlySplit.whileLoop_3.eq_def (projS s) (projC d) pos (toks.map projS)
  rw [hL, hR]
  have hlen : (StringLike.toChars s : List C).length = (projS s).toList.length := by
    rw [← hto s, List.length_map]
  by_cases hlt : pos < (StringLike.toChars s : List C).length
  · have hlt' : pos < (projS s).toList.length := hlen ▸ hlt
    simp only [hlt, hlt', StringLike.toChars_string, ↓reduceIte]
    have hpred : ∀ c : C, (c != d) = (projC c != projC d) := fun c => by simp [bne, hbeq]
    have hcw := map_collectWhile projC (fun c => c != d) (fun c => c != projC d) hpred
      (StringLike.toChars s) (pos + 1)
    rw [hto s] at hcw
    have hfst : projS (collectCodePoints (fun c => c != d) s (pos + 1)).1 =
        (collectCodePoints (fun c => c != projC d) (projS s) (pos + 1)).1 := by
      simp only [collectCodePoints, hof, StringLike.toChars_string, StringLike.ofChars_string]
      exact congrArg String.ofList (congrArg Prod.fst hcw)
    have hsnd : (collectCodePoints (fun c => c != d) s (pos + 1)).2 =
        (collectCodePoints (fun c => c != projC d) (projS s) (pos + 1)).2 := by
      simp only [collectCodePoints_snd, StringLike.toChars_string]
      exact congrArg Prod.snd hcw
    have htoks : (Infra.listAppend toks (collectCodePoints (fun c => c != d) s (pos + 1)).1).map projS =
        Infra.listAppend (toks.map projS)
          (collectCodePoints (fun c => c != projC d) (projS s) (pos + 1)).1 := by
      simp [Infra.listAppend, hfst]
    rw [← hsnd, ← htoks]
    exact strictlySplit_loop_map_proj projS projC hto hof hbeq s d
      (collectCodePoints (fun c => c != d) s (pos + 1)).2
      (Infra.listAppend toks (collectCodePoints (fun c => c != d) s (pos + 1)).1)
  · have hlt' : ¬(pos < (projS s).toList.length) := hlen ▸ hlt
    simp only [hlt, hlt', StringLike.toChars_string, ↓reduceIte]
termination_by (StringLike.toChars s : List C).length - pos
decreasing_by
  have hge := Bikeshed2Lean.collectWhile_ge (fun c => c != d) (StringLike.toChars s) (pos + 1)
  simp only [collectCodePoints_snd] at *
  omega

private theorem strictlySplit_map_proj {S C : Type} [StringLike S C] [CharLike C]
    (projS : S → String) (projC : C → Char)
    (hto : ∀ s : S, (StringLike.toChars s : List C).map projC = (projS s).toList)
    (hof : ∀ cs : List C, projS (StringLike.ofChars cs) = String.ofList (cs.map projC))
    (hbeq : ∀ x y : C, (x == y) = (projC x == projC y))
    (s : S) (d : C) :
    (Infra.strictlySplit s d).map projS = Infra.strictlySplit (projS s) (projC d) := by
  dsimp only [Infra.strictlySplit]
  have hpred : ∀ c : C, (c != d) = (projC c != projC d) := fun c => by simp [bne, hbeq]
  have hcw := map_collectWhile projC (fun c => c != d) (fun c => c != projC d) hpred
    (StringLike.toChars s) 0
  rw [hto s] at hcw
  have hfst : projS (collectCodePoints (fun c => c != d) s 0).1 =
      (collectCodePoints (fun c => c != projC d) (projS s) 0).1 := by
    simp only [collectCodePoints, hof, StringLike.toChars_string, StringLike.ofChars_string]
    exact congrArg String.ofList (congrArg Prod.fst hcw)
  have hsnd : (collectCodePoints (fun c => c != d) s 0).2 =
      (collectCodePoints (fun c => c != projC d) (projS s) 0).2 := by
    simp only [collectCodePoints_snd, StringLike.toChars_string]
    exact congrArg Prod.snd hcw
  have htoks : (Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1).map projS =
      Infra.listAppend [] (collectCodePoints (fun c => c != projC d) (projS s) 0).1 := by
    simp [Infra.listAppend, hfst]
  have hloop := strictlySplit_loop_map_proj projS projC hto hof hbeq s d
    (collectCodePoints (fun c => c != d) s 0).2
    (Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1)
  rw [hsnd, htoks] at hloop
  cases h1 : strictlySplit.whileLoop_3 s d
      (collectCodePoints (fun c => c != d) s 0).2
      (Infra.listAppend [] (collectCodePoints (fun c => c != d) s 0).1) with
  | error r1 =>
      rw [hsnd] at h1
      rw [h1] at hloop
      cases h2 : strictlySplit.whileLoop_3 (projS s) (projC d)
          (collectCodePoints (fun c => c != projC d) (projS s) 0).2
          (Infra.listAppend [] (collectCodePoints (fun c => c != projC d) (projS s) 0).1) with
      | error r2 => rw [h2] at hloop; exact hloop
      | ok p2 => rw [h2] at hloop; exact hloop
  | ok p1 =>
      rw [hsnd] at h1
      rw [h1] at hloop
      cases h2 : strictlySplit.whileLoop_3 (projS s) (projC d)
          (collectCodePoints (fun c => c != projC d) (projS s) 0).2
          (Infra.listAppend [] (collectCodePoints (fun c => c != projC d) (projS s) 0).1) with
      | error r2 => rw [h2] at hloop; exact hloop
      | ok p2 => rw [h2] at hloop; exact hloop

public theorem asciiLowerChar_asciiCodePoint_val (c : ASCIICodePoint) :
    (Infra.asciiLowerChar c).val = Infra.asciiLowerChar c.val := by
  simp only [Infra.asciiLowerChar, Infra.isASCIIUpperAlpha, CharLike.toNat_asciiCodePoint,
    CharLike.toNat_char, CharLike.ofNat_asciiCodePoint, CharLike.ofNat_char]
  by_cases hup : 0x0041 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x005A
  · have hcond : (decide (0x0041 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x005A)) = true := by
      simp [hup]
    simp only [hcond, ↓reduceIte]
    exact ASCIICodePoint.ofNat_val_of_le (c.val.toNat + 32) (by omega)
  · have hcond : (decide (0x0041 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x005A)) = false := by
      simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

public theorem asciiLowerChar_isomorphicCodePoint_val (c : IsomorphicCodePoint) :
    (Infra.asciiLowerChar c).val = Infra.asciiLowerChar c.val := by
  simp only [Infra.asciiLowerChar, Infra.isASCIIUpperAlpha, CharLike.toNat_isomorphicCodePoint,
    CharLike.toNat_char, CharLike.ofNat_isomorphicCodePoint, CharLike.ofNat_char]
  by_cases hup : 0x0041 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x005A
  · have hcond : (decide (0x0041 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x005A)) = true := by
      simp [hup]
    simp only [hcond, ↓reduceIte]
    exact IsomorphicCodePoint.ofNat_val_of_le (c.val.toNat + 32) (by omega)
  · have hcond : (decide (0x0041 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x005A)) = false := by
      simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

public theorem asciiUpperChar_asciiCodePoint_val (c : ASCIICodePoint) :
    (Infra.asciiUpperChar c).val = Infra.asciiUpperChar c.val := by
  simp only [Infra.asciiUpperChar, Infra.isASCIILowerAlpha, CharLike.toNat_asciiCodePoint,
    CharLike.toNat_char, CharLike.ofNat_asciiCodePoint, CharLike.ofNat_char]
  by_cases hlo : 0x0061 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x007A
  · have hcond : (decide (0x0061 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x007A)) = true := by
      simp [hlo]
    simp only [hcond, ↓reduceIte]
    exact ASCIICodePoint.ofNat_val_of_le (c.val.toNat - 32) (by omega)
  · have hcond : (decide (0x0061 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x007A)) = false := by
      simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

public theorem asciiUpperChar_isomorphicCodePoint_val (c : IsomorphicCodePoint) :
    (Infra.asciiUpperChar c).val = Infra.asciiUpperChar c.val := by
  simp only [Infra.asciiUpperChar, Infra.isASCIILowerAlpha, CharLike.toNat_isomorphicCodePoint,
    CharLike.toNat_char, CharLike.ofNat_isomorphicCodePoint, CharLike.ofNat_char]
  by_cases hlo : 0x0061 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x007A
  · have hcond : (decide (0x0061 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x007A)) = true := by
      simp [hlo]
    simp only [hcond, ↓reduceIte]
    exact IsomorphicCodePoint.ofNat_val_of_le (c.val.toNat - 32) (by omega)
  · have hcond : (decide (0x0061 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0x007A)) = false := by
      simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

public theorem asciiLowercase_asciiString_val (s : ASCIIString) :
    (Infra.asciiLowercase s).val = Infra.asciiLowercase s.val := by
  simp only [Infra.asciiLowercase, StringLike.ofChars_asciiString_val, StringLike.ofChars_string,
    StringLike.toChars_string, List.map_map]
  rw [← StringLike.toChars_asciiString_map_val s, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact asciiLowerChar_asciiCodePoint_val c

public theorem asciiLowercase_isomorphicString_val (s : IsomorphicString) :
    (Infra.asciiLowercase s).val = Infra.asciiLowercase s.val := by
  simp only [Infra.asciiLowercase, StringLike.ofChars_isomorphicString_val, StringLike.ofChars_string,
    StringLike.toChars_string, List.map_map]
  rw [← StringLike.toChars_isomorphicString_map_val s, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact asciiLowerChar_isomorphicCodePoint_val c

public theorem asciiUppercase_asciiString_val (s : ASCIIString) :
    (Infra.asciiUppercase s).val = Infra.asciiUppercase s.val := by
  simp only [Infra.asciiUppercase, StringLike.ofChars_asciiString_val, StringLike.ofChars_string,
    StringLike.toChars_string, List.map_map]
  rw [← StringLike.toChars_asciiString_map_val s, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact asciiUpperChar_asciiCodePoint_val c

public theorem asciiUppercase_isomorphicString_val (s : IsomorphicString) :
    (Infra.asciiUppercase s).val = Infra.asciiUppercase s.val := by
  simp only [Infra.asciiUppercase, StringLike.ofChars_isomorphicString_val, StringLike.ofChars_string,
    StringLike.toChars_string, List.map_map]
  rw [← StringLike.toChars_isomorphicString_map_val s, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact asciiUpperChar_isomorphicCodePoint_val c

public theorem stripNewlines_asciiString_val (s : ASCIIString) :
    (Infra.stripNewlines s).val = Infra.stripNewlines s.val := by
  simp only [Infra.stripNewlines, StringLike.ofChars_asciiString_val, StringLike.ofChars_string,
    StringLike.toChars_string]
  rw [← StringLike.toChars_asciiString_map_val s, List.filter_map]
  rfl

public theorem stripNewlines_isomorphicString_val (s : IsomorphicString) :
    (Infra.stripNewlines s).val = Infra.stripNewlines s.val := by
  simp only [Infra.stripNewlines, StringLike.ofChars_isomorphicString_val, StringLike.ofChars_string,
    StringLike.toChars_string]
  rw [← StringLike.toChars_isomorphicString_map_val s, List.filter_map]
  rfl

public theorem normalizeNewlines_asciiString_val (s : ASCIIString) :
    (Infra.normalizeNewlines s).val = Infra.normalizeNewlines s.val := by
  simp only [Infra.normalizeNewlines, StringLike.ofChars_asciiString_val, StringLike.ofChars_string,
    StringLike.toChars_string, CharLike.ofChar_char, CharLike.ofChar_asciiCodePoint, List.map_map]
  have hr : (ASCIICodePoint.ofChar '\r').val = '\r' := by decide
  have hn : (ASCIICodePoint.ofChar '\n').val = '\n' := by decide
  have hrep := map_replacePair ASCIICodePoint.val
    (ASCIICodePoint.ofChar '\r') (ASCIICodePoint.ofChar '\n') (ASCIICodePoint.ofChar '\n')
    ASCIICodePoint.beq_eq (StringLike.toChars s)
  rw [hr, hn, StringLike.toChars_asciiString_map_val s] at hrep
  rw [← hrep, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, CharLike.toNat_asciiCodePoint, CharLike.toNat_char]
  split
  · exact hn
  · rfl

public theorem normalizeNewlines_isomorphicString_val (s : IsomorphicString) :
    (Infra.normalizeNewlines s).val = Infra.normalizeNewlines s.val := by
  simp only [Infra.normalizeNewlines, StringLike.ofChars_isomorphicString_val,
    StringLike.ofChars_string, StringLike.toChars_string, CharLike.ofChar_char,
    CharLike.ofChar_isomorphicCodePoint, List.map_map]
  have hr : (IsomorphicCodePoint.ofChar '\r').val = '\r' := by decide
  have hn : (IsomorphicCodePoint.ofChar '\n').val = '\n' := by decide
  have hrep := map_replacePair IsomorphicCodePoint.val
    (IsomorphicCodePoint.ofChar '\r') (IsomorphicCodePoint.ofChar '\n')
    (IsomorphicCodePoint.ofChar '\n') IsomorphicCodePoint.beq_eq (StringLike.toChars s)
  rw [hr, hn, StringLike.toChars_isomorphicString_map_val s] at hrep
  rw [← hrep, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, CharLike.toNat_isomorphicCodePoint, CharLike.toNat_char]
  split
  · exact hn
  · rfl

public theorem stripLeadingAndTrailingASCIIWhitespace_asciiString_val (s : ASCIIString) :
    (Infra.stripLeadingAndTrailingASCIIWhitespace s).val =
      Infra.stripLeadingAndTrailingASCIIWhitespace s.val := by
  simp only [Infra.stripLeadingAndTrailingASCIIWhitespace, StringLike.ofChars_asciiString_val,
    StringLike.ofChars_string, StringLike.toChars_string]
  rw [map_trimList ASCIICodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    StringLike.toChars_asciiString_map_val s]

public theorem stripLeadingAndTrailingASCIIWhitespace_isomorphicString_val (s : IsomorphicString) :
    (Infra.stripLeadingAndTrailingASCIIWhitespace s).val =
      Infra.stripLeadingAndTrailingASCIIWhitespace s.val := by
  simp only [Infra.stripLeadingAndTrailingASCIIWhitespace, StringLike.ofChars_isomorphicString_val,
    StringLike.ofChars_string, StringLike.toChars_string]
  rw [map_trimList IsomorphicCodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    StringLike.toChars_isomorphicString_map_val s]

public theorem stripAndCollapseASCIIWhitespace_asciiString_val (s : ASCIIString) :
    (Infra.stripAndCollapseASCIIWhitespace s).val =
      Infra.stripAndCollapseASCIIWhitespace s.val := by
  simp only [Infra.stripAndCollapseASCIIWhitespace, StringLike.ofChars_asciiString_val,
    StringLike.ofChars_string, StringLike.toChars_string, CharLike.ofChar_char,
    CharLike.ofChar_asciiCodePoint, Bikeshed2Lean.collapseRuns]
  have hsp : (ASCIICodePoint.ofChar ' ').val = ' ' := by decide
  rw [map_trimList ASCIICodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    map_collapseRunsAux ASCIICodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    hsp, StringLike.toChars_asciiString_map_val s]

public theorem stripAndCollapseASCIIWhitespace_isomorphicString_val (s : IsomorphicString) :
    (Infra.stripAndCollapseASCIIWhitespace s).val =
      Infra.stripAndCollapseASCIIWhitespace s.val := by
  simp only [Infra.stripAndCollapseASCIIWhitespace, StringLike.ofChars_isomorphicString_val,
    StringLike.ofChars_string, StringLike.toChars_string, CharLike.ofChar_char,
    CharLike.ofChar_isomorphicCodePoint, Bikeshed2Lean.collapseRuns]
  have hsp : (IsomorphicCodePoint.ofChar ' ').val = ' ' := by decide
  rw [map_trimList IsomorphicCodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    map_collapseRunsAux IsomorphicCodePoint.val isASCIIWhitespace isASCIIWhitespace (fun _ => rfl),
    hsp, StringLike.toChars_isomorphicString_map_val s]

public theorem strictlySplit_asciiString_map_val (s : ASCIIString) (d : ASCIICodePoint) :
    (Infra.strictlySplit s d).map ASCIIString.val = Infra.strictlySplit s.val d.val :=
  strictlySplit_map_proj ASCIIString.val ASCIICodePoint.val
    StringLike.toChars_asciiString_map_val StringLike.ofChars_asciiString_val
    ASCIICodePoint.beq_eq s d

public theorem strictlySplit_isomorphicString_map_val (s : IsomorphicString)
    (d : IsomorphicCodePoint) :
    (Infra.strictlySplit s d).map IsomorphicString.val = Infra.strictlySplit s.val d.val :=
  strictlySplit_map_proj IsomorphicString.val IsomorphicCodePoint.val
    StringLike.toChars_isomorphicString_map_val StringLike.ofChars_isomorphicString_val
    IsomorphicCodePoint.beq_eq s d

/-! ## Formal Codec Bijection Proofs -/

/-- `isomorphicEncode` is a left inverse of `isomorphicDecode` on all byte sequences. -/
public theorem isomorphicEncode_isomorphicDecode (bs : ByteSequence) :
    isomorphicEncode (isomorphicDecode bs) = bs := by
  simp only [isomorphicEncode, isomorphicDecode, String.toList_ofList, List.map_map]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.map_cons, Function.comp_apply, Bikeshed2Lean.char_ofNat_uint8_toNat,
        UInt8.ofNat_toNat, ih]

/-- `isomorphicDecode` is a left inverse of `isomorphicEncode` on all `IsomorphicString`s. -/
public theorem isomorphicDecode_isomorphicEncode (s : IsomorphicString) :
    isomorphicDecode (isomorphicEncode s) = s := by
  apply IsomorphicString.ext
  have hv := s.valid
  simp only [isIsomorphicString, StringLike.toChars_string, CharLike.toNat_char,
    List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [isomorphicDecode, isomorphicEncode, List.map_map]
  suffices hmap :
      s.val.toList.map ((fun b => Char.ofNat b.toNat) ∘ fun c => UInt8.ofNat c.toNat) =
        s.val.toList by
    rw [hmap, String.ofList_toList]
  have aux : ∀ cs : List Char, (∀ c ∈ cs, c.toNat ≤ 0xFF) →
      cs.map ((fun b => Char.ofNat b.toNat) ∘ fun c => UInt8.ofNat c.toNat) = cs := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
        have hle : c.toNat ≤ 0xFF := hcs c (by simp)
        have hu8 : (UInt8.ofNat c.toNat).toNat = c.toNat := by
          rw [UInt8.toNat_ofNat']
          exact Nat.mod_eq_of_lt (by omega)
        simp only [List.map_cons, Function.comp_apply, hu8, Char.ofNat_toNat,
          ih (fun x hx => hcs x (List.mem_cons_of_mem c hx))]
  exact aux s.val.toList (fun c hc => (hv c hc).2)

/-- `asciiEncode` of any `ASCIIString` produces exclusively ASCII bytes (`0x00..0x7F`). -/
public theorem asciiEncode_all_isASCIIByte (s : ASCIIString) :
    (asciiEncode s).all isASCIIByte = true := by
  have hv := s.valid
  simp only [isASCIIString, isASCIICodePoint, StringLike.toChars_string, CharLike.toNat_char,
    List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [asciiEncode, isomorphicEncode, List.all_eq_true, List.mem_map]
  rintro _ ⟨c, hc, rfl⟩
  have hle := (hv c hc).2
  have hu8 : (UInt8.ofNat c.toNat).toNat = c.toNat := by
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [isASCIIByte, Bool.and_eq_true, decide_eq_true_eq, Bikeshed2Lean.uint8_le_iff_toNat, hu8]
  exact ⟨Nat.zero_le _, hle⟩

/-- `asciiDecode` is a left inverse of `asciiEncode` on all `ASCIIString`s. -/
public theorem asciiDecode_asciiEncode (s : ASCIIString) :
    asciiDecode (asciiEncode s) (asciiEncode_all_isASCIIByte s) = s := by
  apply ASCIIString.ext
  have h := congrArg IsomorphicString.val (isomorphicDecode_isomorphicEncode s.toIsomorphic)
  simpa [asciiDecode, asciiEncode, ASCIIString.toIsomorphic] using h

/-- `asciiEncode` is a left inverse of `asciiDecode` on all ASCII byte sequences. -/
public theorem asciiEncode_asciiDecode (bs : ByteSequence) (h : bs.all isASCIIByte = true) :
    asciiEncode (asciiDecode bs h) = bs := by
  simpa [asciiEncode, asciiDecode] using isomorphicEncode_isomorphicDecode bs

end Infra.Proofs
