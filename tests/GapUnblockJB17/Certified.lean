import GapUnblockJB17.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB17.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB17 "article.tex" using GapUnblockJB17.Proofs
