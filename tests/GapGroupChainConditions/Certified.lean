import GapGroupChainConditions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGroupChainConditions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGroupChainConditions "article.tex" using GapGroupChainConditions.Proofs
