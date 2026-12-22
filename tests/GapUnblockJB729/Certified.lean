import GapUnblockJB729.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB729.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB729 "article.tex" using GapUnblockJB729.Proofs
