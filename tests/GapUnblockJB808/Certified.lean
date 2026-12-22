import GapUnblockJB808.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB808.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB808 "article.tex" using GapUnblockJB808.Proofs
