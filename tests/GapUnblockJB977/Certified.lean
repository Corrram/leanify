import GapUnblockJB977.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB977.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB977 "article.tex" using GapUnblockJB977.Proofs
