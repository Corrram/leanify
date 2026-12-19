import GapLimitBiconePresentations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLimitBiconePresentations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLimitBiconePresentations "article.tex" using GapLimitBiconePresentations.Proofs
