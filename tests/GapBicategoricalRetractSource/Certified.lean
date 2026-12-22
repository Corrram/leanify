import GapBicategoricalRetractSource.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicategoricalRetractSource.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicategoricalRetractSource "article.tex" using GapBicategoricalRetractSource.Proofs
