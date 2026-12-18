import GapUnblockJB235.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB235.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB235 "article.tex" using GapUnblockJB235.Proofs
