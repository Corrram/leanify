import GapFilteredIsomorphismInverseValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFilteredIsomorphismInverseValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFilteredIsomorphismInverseValues "article.tex" using GapFilteredIsomorphismInverseValues.Proofs
