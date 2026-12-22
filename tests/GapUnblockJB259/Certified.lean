import GapUnblockJB259.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB259.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB259 "article.tex" using GapUnblockJB259.Proofs
