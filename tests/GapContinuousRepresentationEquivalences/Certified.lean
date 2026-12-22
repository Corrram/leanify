import GapContinuousRepresentationEquivalences.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapContinuousRepresentationEquivalences.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapContinuousRepresentationEquivalences "article.tex" using GapContinuousRepresentationEquivalences.Proofs
