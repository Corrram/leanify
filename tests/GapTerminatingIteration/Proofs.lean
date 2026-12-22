import GapTerminatingIteration.Article

namespace GapTerminatingIteration.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,a,b,h⟩
  let g := fun x => (f x).getD x
  suffices ∀ count : {n : ℕ // g^[n] a = b}, g^[count.val + 1] a = b from this _
  intro count
  rw [Function.iterate_succ_apply',count.property]
  simp [g,(StateTransition.mem_eval.mp h.down).2]⟩

end GapTerminatingIteration.Proofs
