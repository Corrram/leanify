import GapUnblockJB317.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB317.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB317 "article.tex" using GapUnblockJB317.Proofs
