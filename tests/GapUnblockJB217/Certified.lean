import GapUnblockJB217.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB217.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB217 "article.tex" using GapUnblockJB217.Proofs
