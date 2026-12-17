import GapUnblockJB162.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB162.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB162 "article.tex" using GapUnblockJB162.Proofs
