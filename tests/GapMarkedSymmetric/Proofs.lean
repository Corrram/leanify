import GapMarkedSymmetric.Article

namespace GapMarkedSymmetric.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, n, d, a, s⟩
  exact Sym.fill_filterNe a s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, n, d, a, s⟩
  exact Sym.erase_cons_head s a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, n, a, s⟩
  exact Sym.cons_equiv_eq_equiv_cons X n a s⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨X, a⟩
  rfl⟩

end GapMarkedSymmetric.Proofs
