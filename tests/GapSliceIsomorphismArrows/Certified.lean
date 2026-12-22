import GapSliceIsomorphismArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSliceIsomorphismArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSliceIsomorphismArrows "article.tex" using GapSliceIsomorphismArrows.Proofs
