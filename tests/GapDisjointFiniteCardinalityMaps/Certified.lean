import GapDisjointFiniteCardinalityMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDisjointFiniteCardinalityMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDisjointFiniteCardinalityMaps "article.tex" using GapDisjointFiniteCardinalityMaps.Proofs
