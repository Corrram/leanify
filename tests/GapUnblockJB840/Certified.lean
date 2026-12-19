import GapUnblockJB840.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB840.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB840 "article.tex" using GapUnblockJB840.Proofs
