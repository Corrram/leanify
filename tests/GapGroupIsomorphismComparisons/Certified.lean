import GapGroupIsomorphismComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGroupIsomorphismComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGroupIsomorphismComparisons "article.tex" using GapGroupIsomorphismComparisons.Proofs
