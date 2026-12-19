import GapIntegralClosurePresentations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIntegralClosurePresentations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIntegralClosurePresentations "article.tex" using GapIntegralClosurePresentations.Proofs
