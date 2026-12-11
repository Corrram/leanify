import GapReaderRE1.Article

/-! # Proofs of the claims of `article.tex`

The claims test a reading: equations and composites of morphisms whose ends fit, a component
`\alpha_X` of a natural transformation in a hypothesis, an adjective of the vocabulary that
begins with a standard one, a word with `non-`, and a notion as the object of a comparison
before `and` and the next clause; each proof uses the hypotheses it reads.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReaderRE1.Proofs
open GapReaderRE1 Leanify.Types

-- (`non-` joins the word after it: the hyphenated phrase is the phrase without the hyphen)
#guard (phrase!"non-zero-divisor" : Leanify.Phrase) == phrase!"nonzero-divisor"

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; simp_all⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp_all⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; simp_all⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; simp_all⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; infer_instance⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; exact (h.1 _).1 h.2⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact exists_pair_ne _⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact mul_comm _ _⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; simp_all⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; simp_all⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; simp_all⟩

end GapReaderRE1.Proofs
