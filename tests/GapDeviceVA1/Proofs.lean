import GapDeviceVA1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA1.Proofs
open GapDeviceVA1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y _ f ⟨ψ, h⟩; exact ⟨(ψ : FrameHom X Y), h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ Y _ f ⟨ψ, h⟩; exact ⟨⟨⟨ψ, map_sup ψ⟩, map_inf ψ⟩, h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ Y _ f ⟨ψ, h⟩; subst h; exact map_top ψ⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ Y _ f ⟨ψ, h⟩; subst h; exact map_bot ψ⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ Y _ f ⟨ψ, h⟩; exact ⟨⟨ψ, map_sup ψ⟩, h⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ Y _ f ⟨ψ, h⟩; exact ⟨⟨ψ, map_inf ψ⟩, h⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ Y _ f ⟨ψ, h⟩; subst h; exact OrderHomClass.mono ψ⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro L _ M _ N _ f ⟨ψ, h⟩ g ⟨χ, k⟩; subst h; subst k; exact ⟨χ.comp ψ, rfl⟩⟩

end GapDeviceVA1.Proofs
