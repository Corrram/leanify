import GapUnblockJB294.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB294.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB294 "article.tex" using GapUnblockJB294.Proofs
