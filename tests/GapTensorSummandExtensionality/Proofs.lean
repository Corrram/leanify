import GapTensorSummandExtensionality.Article

namespace GapTensorSummandExtensionality.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,Z,⟨h⟩,⟨l⟩,⟨m'⟩,W,j,A,f,g,⟨r⟩,⟨w⟩⟩
  exact left_tensor_tensorObj₃_ext W f g w⟩

end GapTensorSummandExtensionality.Proofs
