import GapRepresentationCohomologyModels.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRepresentationCohomologyModels.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRepresentationCohomologyModels "article.tex" using GapRepresentationCohomologyModels.Proofs
