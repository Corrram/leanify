import GapCoreflectiveNaturalityComponent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoreflectiveNaturalityComponent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoreflectiveNaturalityComponent "article.tex" using GapCoreflectiveNaturalityComponent.Proofs
