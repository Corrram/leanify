import GapUnblockJB749.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB749.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB749 "article.tex" using GapUnblockJB749.Proofs
