import GapBicategoricalUniversalRightLiftFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicategoricalUniversalRightLiftFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicategoricalUniversalRightLiftFactorizations "article.tex" using GapBicategoricalUniversalRightLiftFactorizations.Proofs
