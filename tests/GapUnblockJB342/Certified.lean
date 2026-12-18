import GapUnblockJB342.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB342.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB342 "article.tex" using GapUnblockJB342.Proofs
