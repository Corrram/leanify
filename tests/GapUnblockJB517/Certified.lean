import GapUnblockJB517.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB517.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB517 "article.tex" using GapUnblockJB517.Proofs
