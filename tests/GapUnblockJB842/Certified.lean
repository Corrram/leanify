import GapUnblockJB842.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB842.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB842 "article.tex" using GapUnblockJB842.Proofs
