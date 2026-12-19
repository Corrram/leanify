import Leanify.Meta
import Leanify.Readable
import Leanify.Certify
set_option maxRecDepth 100000
set_option maxHeartbeats 0
#leanify_article Trial "article.tex" "fnv1a64:4073b9068a8e6e96"
#leanify_semantics Trial "article.tex"
namespace Trial.Proofs
theorem proof0 : obligation0 := by
  refine ⟨True.intro, ?_⟩
  unfold claim0
  rintro m _ n _ k _ ⟨⟨h,a⟩,b,c⟩
  exact ⟨h, le_antisymm b (c.trans a), le_antisymm c (a.trans b)⟩

theorem satisfied0 : satisfiable0 := by leanify_values 2 3 3

theorem refute1 : meaningful1 ∧ ¬ claim1 := by
  constructor
  · unfold meaningful1
    intro k hk f
    simp [hk.1]
  · intro h
    have e := h 2 ⟨⟨2, by norm_num⟩, le_rfl⟩ 0
      ⟨⟨⟨0, by norm_num⟩, le_rfl⟩, by norm_num [Leanify.Prelude.zpow]⟩
    norm_num [Leanify.Prelude.zpow] at e

theorem proof2 : obligation2 := by
  constructor
  · unfold meaningful2
    intro k hk f
    simp [hk.1]
  · unfold claim2
    rintro k _ f ⟨⟨_,hf⟩,h⟩
    exact ⟨by linarith, by ring, by linarith⟩

theorem satisfied1 : satisfiable1 := by
  refine ⟨2, ⟨⟨2, by norm_num⟩, le_rfl⟩, 0, ⟨⟨0, by norm_num⟩, le_rfl⟩, ?_⟩
  norm_num [Leanify.Prelude.zpow]

end Trial.Proofs

#leanify_certify Trial "article.tex" using Trial.Proofs
#print axioms Trial.certificate

set_option leanify.kernel true
set_option leanify.chunk 1
set_option Elab.async false
#leanify_article Trial.Audit "article.tex" "fnv1a64:4073b9068a8e6e96"
theorem Trial.Audit.built : Leanify.compileArticle Trial.vocab Trial.source = some Trial.doc := Trial.Audit.compiled
#print axioms Trial.Audit.built
