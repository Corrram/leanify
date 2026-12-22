import GapUnblockJB621.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB621.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB621 "article.tex" using GapUnblockJB621.Proofs
