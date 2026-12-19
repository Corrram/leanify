import GapUnblockJB1394.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1394.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1394 "article.tex" using GapUnblockJB1394.Proofs
