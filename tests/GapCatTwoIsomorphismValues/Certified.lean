import GapCatTwoIsomorphismValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatTwoIsomorphismValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatTwoIsomorphismValues "article.tex" using GapCatTwoIsomorphismValues.Proofs
