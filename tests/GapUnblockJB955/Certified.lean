import GapUnblockJB955.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB955.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB955 "article.tex" using GapUnblockJB955.Proofs
