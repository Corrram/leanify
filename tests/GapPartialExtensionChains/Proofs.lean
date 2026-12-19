import GapPartialExtensionChains.Article

namespace GapPartialExtensionChains.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.n
  let := D.q
  let := D.a
  let := D.b
  let := D.c
  let := D.j
  exact congrArg (Sigma.mk D) (((Module.Baer.ExtensionOf.max D.hc D.hn).is_extension D.v).symm.trans ((Module.Baer.extensionOfMaxAdjoin D.i D.f D.h D.y).is_extension D.v))⟩

end GapPartialExtensionChains.Proofs
