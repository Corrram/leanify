import GapUnblockJB876.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB876.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB876 "article.tex" using GapUnblockJB876.Proofs
