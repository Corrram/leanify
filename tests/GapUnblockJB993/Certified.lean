import GapUnblockJB993.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB993.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB993 "article.tex" using GapUnblockJB993.Proofs
