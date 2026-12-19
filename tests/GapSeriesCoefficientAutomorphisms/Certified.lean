import GapSeriesCoefficientAutomorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSeriesCoefficientAutomorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSeriesCoefficientAutomorphisms "article.tex" using GapSeriesCoefficientAutomorphisms.Proofs
