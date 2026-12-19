import GapUnblockJB853.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB853.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB853 "article.tex" using GapUnblockJB853.Proofs
