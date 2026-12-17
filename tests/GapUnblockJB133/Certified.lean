import GapUnblockJB133.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB133.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB133 "article.tex" using GapUnblockJB133.Proofs
