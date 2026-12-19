import GapUnblockJB644.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB644.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB644 "article.tex" using GapUnblockJB644.Proofs
