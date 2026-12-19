import GapUnblockJB482.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB482.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB482 "article.tex" using GapUnblockJB482.Proofs
