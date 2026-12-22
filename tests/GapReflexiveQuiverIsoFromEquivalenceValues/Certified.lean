import GapReflexiveQuiverIsoFromEquivalenceValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReflexiveQuiverIsoFromEquivalenceValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReflexiveQuiverIsoFromEquivalenceValues "article.tex" using GapReflexiveQuiverIsoFromEquivalenceValues.Proofs
