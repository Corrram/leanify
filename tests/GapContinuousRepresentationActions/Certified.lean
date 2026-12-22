import GapContinuousRepresentationActions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapContinuousRepresentationActions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapContinuousRepresentationActions "article.tex" using GapContinuousRepresentationActions.Proofs
