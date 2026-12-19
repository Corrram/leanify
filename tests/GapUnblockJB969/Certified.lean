import GapUnblockJB969.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB969.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB969 "article.tex" using GapUnblockJB969.Proofs
