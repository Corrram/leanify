import GapUnblockJB604.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB604.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB604 "article.tex" using GapUnblockJB604.Proofs
