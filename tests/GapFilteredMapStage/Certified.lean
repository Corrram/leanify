import GapFilteredMapStage.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFilteredMapStage.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFilteredMapStage "article.tex" using GapFilteredMapStage.Proofs
