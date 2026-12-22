import GapUnblockJB752.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB752.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB752 "article.tex" using GapUnblockJB752.Proofs
