import GapUnblockJB203.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB203.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB203 "article.tex" using GapUnblockJB203.Proofs
