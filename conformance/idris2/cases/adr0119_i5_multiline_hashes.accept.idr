a : String
a = """
  zero
  """

b : String
b = #"""
  one "" """
  """#

c : String
c = ##"""
  two """# \#{x}
  """##
