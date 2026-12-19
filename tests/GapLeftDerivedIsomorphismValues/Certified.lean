import GapLeftDerivedIsomorphismValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftDerivedIsomorphismValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftDerivedIsomorphismValues "article.tex" using GapLeftDerivedIsomorphismValues.Proofs
