import GapSortQC15.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC15.Proofs
open GapSortQC15 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X S M; ext w; exact NFA.mem_accepts_reverse⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X S M; exact NFA.toεNFA_correct M⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X S M; exact εNFA.toNFA_correct M⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; exact ⟨1, by norm_num⟩, by
  unfold claim3; intro a b h; subst h; simp⟩

end GapSortQC15.Proofs
