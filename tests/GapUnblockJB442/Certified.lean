import GapUnblockJB442.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB442.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB442 "article.tex" using GapUnblockJB442.Proofs
