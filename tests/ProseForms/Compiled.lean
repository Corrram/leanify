import Leanify.Meta
import Leanify.Library.Fields

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ProseForms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["polynomials", "series"]

#leanify_article ProseForms "article.tex" "fnv1a64:95b24a98d49e39df" with ProseForms.vocabulary
